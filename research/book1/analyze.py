"""Conservative, reproducible Book I research inventory and bounded probes.

Run from the repository root: python -X utf8 research/book1/analyze.py
The pipeline never edits CanonLaw/ or generated candidate rules.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"
sys.path.insert(0, str(ROOT / "tools"))
from audit import declarations as scan_declarations  # noqa: E402
from citations import refs as parse_refs  # noqa: E402

EXPECTED_CANONS = set(range(1, 204))
EXPECTED_CLAUSES = 367
DECL_KIND = {"theorem", "lemma", "def", "abbrev", "opaque", "structure", "inductive"}
SIGNALS = {
    "permission": ("may", "permitted", "permission", "licet"),
    "prohibition": ("prohibit", "forbidden", "mustnot", "cannot"),
    "obligation": ("duty", "must", "obligation", "required"),
    "exception": ("exception", "unless", "contrary", "alternate", "otherwise"),
    "validity": ("valid", "invalid", "null", "ineffective"),
    "authority": ("authority", "competence", "power", "delegate", "ordinary"),
    "deadline": ("deadline", "timely", "late", "month", "days", "within"),
}


def read_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def write_json(path: Path, value) -> None:
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
                    encoding="utf-8")


def write_csv(path: Path, rows: list[dict], fields: list[str]) -> None:
    with path.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def production_hashes() -> dict[str, str]:
    return {p.relative_to(ROOT).as_posix(): sha256(p)
            for p in sorted((ROOT / "CanonLaw").rglob("*.lean"))}


def path_label(path: Path) -> str:
    try:
        return path.relative_to(ROOT).as_posix()
    except ValueError:
        return str(path)


def run_command(args: list[str], *, timeout: int = 600) -> str:
    p = subprocess.run(args, cwd=ROOT, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", timeout=timeout)
    if p.returncode:
        raise RuntimeError(f"{' '.join(args)} failed ({p.returncode}):\n"
                           + (p.stdout + p.stderr)[-6000:])
    return p.stdout + p.stderr


def clause_id(canon: int, clause: str) -> str:
    return f"c{canon}.{clause}"


def load_inventory(coverage_path: Path, witness_path: Path):
    if not witness_path.is_file():
        raise FileNotFoundError(
            f"Local source witness required at {witness_path}. "
            "It is intentionally Git-ignored; supply the repository's local corpus. "
            "The engine will not fetch or invent source text.")
    coverage = read_json(coverage_path)
    witness = read_json(witness_path)
    provisions = coverage.get("provisions", [])
    witness_canons = witness.get("canons", [])[:203]
    expected = [(int(c["id"]), x["id"]) for c in witness_canons
                for x in c["clauses"]]
    actual = [(int(x["canon"]), x["clause"]) for x in provisions]
    if len(expected) != EXPECTED_CLAUSES or len(actual) != EXPECTED_CLAUSES:
        raise ValueError(f"Book I must contain {EXPECTED_CLAUSES} clauses: "
                         f"witness={len(expected)}, coverage={len(actual)}")
    if len(set(actual)) != len(actual) or set(actual) != set(expected):
        missing = sorted(set(expected) - set(actual))
        extra = sorted(set(actual) - set(expected))
        raise ValueError(f"coverage mismatch: missing={missing}, extra={extra}")
    if {n for n, _ in actual} != EXPECTED_CANONS:
        raise ValueError("coverage must include every canon 1–203")
    witness_by_key = {(int(c["id"]), x["id"]): x for c in witness_canons
                      for x in c["clauses"]}
    return coverage, provisions, witness_by_key


def target_clause(target: int, paragraph: str | None, item: str | None,
                  by_canon: dict[int, list[str]]) -> tuple[str | None, str]:
    clauses = by_canon.get(target)
    if not clauses:
        return None, "outside_book_i"
    if paragraph is not None:
        sought = f"p{paragraph}" + (f"i{item}" if item else "")
        return (clause_id(target, sought), "exact_clause") if sought in clauses else (None, "unresolved_clause")
    if item is not None:
        sought = f"maini{item}"
        return (clause_id(target, sought), "exact_clause") if sought in clauses else (None, "unresolved_clause")
    sought = "main" if "main" in clauses else clauses[0]
    return clause_id(target, sought), "canon_anchor"


def textual_references(provisions: list[dict], witness_by_key: dict):
    by_canon = defaultdict(list)
    for p in provisions:
        by_canon[int(p["canon"])].append(p["clause"])
    edges, external, unresolved = [], [], []
    for p in provisions:
        canon, clause = int(p["canon"]), p["clause"]
        source = witness_by_key[canon, clause]
        latin = source.get("latin_text") or source.get("text") or ""
        for ref in parse_refs(latin):
            raw = {"source": clause_id(canon, clause), "surface": ref["surface"],
                   "source_span_within_latin_clause": ref["source_span"],
                   "parse_status": ref["parse_status"],
                   "target_canon": int(ref["target"]) if ref["target"] else None,
                   "paragraph": ref.get("paragraph"), "item": ref.get("item"),
                   "source_kind": "local_latin_witness"}
            if raw["target_canon"] is None or ref["parse_status"] != "parsed":
                unresolved.append(raw)
                continue
            node, resolution = target_clause(raw["target_canon"],
                                             ref.get("paragraph"), ref.get("item"), by_canon)
            raw["resolution"] = resolution
            raw["target"] = node
            if resolution == "outside_book_i":
                external.append(raw)
            elif node is None:
                unresolved.append(raw)
            else:
                edges.append(raw)
    return edges, external, unresolved


def source_declarations():
    files = sorted((ROOT / "CanonLaw" / "Stage4").glob("*.lean"))
    rows, violations = scan_declarations(files)
    if violations:
        raise ValueError(f"forbidden token in Stage 4 source: {violations[:5]}")
    return rows


def inspect_lean(names: set[str], skip: bool):
    if skip:
        return {}, {"status": "skipped", "reason": "--skip-lean requested"}
    RESULTS.mkdir(parents=True, exist_ok=True)
    (RESULTS / "declaration-names.txt").write_text("\n".join(sorted(names)) + "\n",
                                                   encoding="utf-8")
    build = run_command(["lake", "build"], timeout=900)
    output = run_command(["lake", "env", "lean",
                          "research/book1/proofs/Inspect.lean"], timeout=900)
    rows = read_json(RESULTS / "lean-dependencies.json")
    by_name = {r["name"]: r for r in rows}
    if set(by_name) != names:
        raise ValueError("Lean inspector omitted or duplicated declaration names")
    return by_name, {"status": "performed", "method": "Lean environment getUsedConstants",
                     "inspected_names": len(rows), "found_names": sum(r["found"] for r in rows),
                     "build_tail": build.strip().splitlines()[-1],
                     "lean_tail": output.strip().splitlines()[-1]}


def resolve_registry_names(provisions: list[dict], source_rows: list[dict],
                           kernel_rows: dict):
    source_by_name = {r["name"]: r for r in source_rows}
    by_suffix = defaultdict(list)
    for name in source_by_name:
        by_suffix[name.rsplit(".", 1)[-1]].append(name)
    resolved, unresolved = {}, []
    for p in provisions:
        key = clause_id(int(p["canon"]), p["clause"])
        out = []
        for claim in p.get("lean_declarations", []):
            source_row = source_by_name.get(claim)
            status = "exact_source_declaration" if source_row else None
            name = claim
            if source_row is None:
                candidates = by_suffix[claim.rsplit(".", 1)[-1]]
                if len(candidates) == 1:
                    name = candidates[0]
                    source_row = source_by_name[name]
                    status = "unique_name_requalification"
                elif kernel_rows.get(claim, {}).get("found"):
                    status = "kernel_member_not_source_head"
                else:
                    status = "unresolved_registry_name"
            row = {"claimed_name": claim, "resolved_name": name if status != "unresolved_registry_name" else None,
                   "resolution": status, "kind": source_row["kind"] if source_row else
                   ("kernel_member" if status == "kernel_member_not_source_head" else None),
                   "proposition_family": kernel_rows.get(name, {}).get("returns_prop_sort"),
                   "proposition_statement": kernel_rows.get(name, {}).get("proposition"),
                   "file": source_row["file"] if source_row else None,
                   "line": source_row["line"] if source_row else None}
            out.append(row)
            if status == "unresolved_registry_name":
                unresolved.append({"clause": key, "name": claim})
        resolved[key] = out
    return resolved, unresolved


def declaration_dependencies(resolved: dict, kernel_rows: dict):
    owner = defaultdict(set)
    for clause, rows in resolved.items():
        for row in rows:
            if row["resolved_name"]:
                owner[row["resolved_name"]].add(clause)
    direct = []
    collapsed = defaultdict(lambda: {"supporting_constants": set(), "kinds": set()})
    for source, clause_set in owner.items():
        info = kernel_rows.get(source, {})
        if not info.get("found"):
            continue
        for field, kind in (("type_dependencies", "type"), ("value_dependencies", "value")):
            for target in set(info.get(field, [])):
                if target == source or not target.startswith("CanonLaw.Stage4."):
                    continue
                target_clauses = owner.get(target, set())
                direct.append({"source_constant": source, "target_constant": target,
                               "dependency_kind": kind, "source_clauses": sorted(clause_set),
                               "target_clauses": sorted(target_clauses),
                               "interpretation": "mathematical_constant_use_only"})
                for a in clause_set:
                    for b in target_clauses:
                        if a == b:
                            continue
                        entry = collapsed[a, b]
                        entry["supporting_constants"].add((source, target))
                        entry["kinds"].add(kind)
    edges = [{"source": a, "target": b, "dependency_kinds": sorted(v["kinds"]),
              "support_count": len(v["supporting_constants"]),
              "interpretation": "mathematical_constant_use_only"}
             for (a, b), v in sorted(collapsed.items())]
    return direct, edges


def strongly_connected(nodes: list[str], edges: list[dict]) -> list[list[str]]:
    adjacency = defaultdict(set)
    for edge in edges:
        adjacency[edge["source"]].add(edge["target"])
    index, stack, on_stack, low, number, components = 0, [], set(), {}, {}, []

    def visit(v: str):
        nonlocal index
        number[v] = low[v] = index
        index += 1
        stack.append(v)
        on_stack.add(v)
        for w in sorted(adjacency[v]):
            if w not in number:
                visit(w)
                low[v] = min(low[v], low[w])
            elif w in on_stack:
                low[v] = min(low[v], number[w])
        if low[v] == number[v]:
            component = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                component.append(w)
                if w == v:
                    break
            if len(component) > 1:
                components.append(sorted(component))

    for node in nodes:
        if node not in number:
            visit(node)
    return sorted(components, key=lambda x: (-len(x), x))


def signals(names: list[str]) -> list[str]:
    joined = " ".join(n.rsplit(".", 1)[-1].lower() for n in names)
    return sorted(k for k, words in SIGNALS.items() if any(w in joined for w in words))


def bounded_cases() -> list[dict]:
    """Finite arithmetic gates only; these are not complete legal decisions."""
    rows = []
    for electorate in range(1, 9):
        for votes in range(electorate):
            before = 2 * votes > electorate
            after = 2 * (votes + 1) > electorate
            if before != after:
                rows.append({"gate": "Canon119.HasAbsoluteMajority",
                             "electorate": electorate, "before_votes": votes,
                             "after_votes": votes + 1, "changed_facts": 1,
                             "before": before, "after": after,
                             "scope": "count_gate_only"})
    for electorate in range(1, 9):
        for overlooked in range(electorate):
            before = electorate < 3 * overlooked
            after = electorate < 3 * (overlooked + 1)
            if before != after:
                rows.append({"gate": "Canon166p3.MoreThanOneThirdOverlooked",
                             "electorate": electorate, "before_overlooked": overlooked,
                             "after_overlooked": overlooked + 1,
                             "changed_facts": 1, "before": before, "after": after,
                             "scope": "count_gate_only; actual attendance separate"})
    return rows


def generate_boundary_lean(cases: list[dict]) -> Path:
    path = HERE / "proofs" / "GeneratedBoundaries.lean"
    lines = ["import CanonLaw.Stage4.CollegialVoting", "", "-- Generated finite arithmetic checks; no legal conclusion is asserted."]
    for row in cases:
        if row["gate"].startswith("Canon119"):
            n, a, b = row["electorate"], row["before_votes"], row["after_votes"]
            lines += [f"example : ¬ CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority {a} {n} := by",
                      "  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority", "  decide",
                      f"example : CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority {b} {n} := by",
                      "  unfold CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority", "  decide"]
        else:
            n, a, b = row["electorate"], row["before_overlooked"], row["after_overlooked"]
            lines += [f"example : ¬ ({n} < 3 * {a}) := by decide",
                      f"example : {n} < 3 * {b} := by decide"]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


def verify_probes(skip: bool, cases: list[dict]):
    generated = generate_boundary_lean(cases)
    if skip:
        return {"status": "skipped", "reason": "--skip-lean requested", "files": [generated.as_posix()]}
    files = [HERE / "proofs" / "ResearchWitnesses.lean", generated]
    witness_source = files[0].read_text(encoding="utf-8")
    expected = ["zero_ballots_select_older_in_current_canon119_model",
                "zero_ballots_also_pass_canon176_wrapper",
                "mixed_home_kinds_separate_canon104_readings",
                "duplicate_same_round_blocks_linked_group_route",
                "no_quorum_and_canon176_election_cannot_coexist",
                "one_added_ballot_changes_demonstrated_canon176_winner"]
    missing = [name for name in expected if not re.search(r"\btheorem\s+" + name + r"\b", witness_source)]
    if missing:
        raise ValueError(f"research proof declarations missing: {missing}")
    for path in files:
        run_command(["lake", "env", "lean", path.relative_to(ROOT).as_posix()], timeout=600)
    return {"status": "performed", "files": [p.relative_to(ROOT).as_posix() for p in files],
            "compiled": True}


def finding(identifier: str, status: str, category: str, title: str,
            clauses: list[str], explanation: str, evidence: str, proof: str,
            importance: int, novelty: int, strength: int,
            premises: str = "") -> dict:
    canons = sorted({int(x.split(".")[0][1:]) for x in clauses})
    return {"id": identifier, "status": status, "category": category,
            "title": title, "clauses": ";".join(clauses),
            "canons": ";".join(map(str, canons)), "description": explanation,
            "evidence": evidence, "proof": proof, "premises": premises,
            "importance": importance, "novelty": novelty,
            "interacting_canons": len(canons), "verification_strength": strength,
            "rank_score": 4 * importance + 2 * novelty + len(canons) + 3 * strength}


def make_findings(probe_status: dict, unresolved: list[dict],
                  provisions: list[dict]) -> list[dict]:
    rows = []
    partial = [p for p in provisions if p["mathematical_formalization"] !=
               "complete_relative_to_local_witness"]
    if partial:
        rows.append(finding("B1-COVERAGE-001", "verified", "model_coverage",
            "Coverage record identifies an incomplete Book I clause",
            [clause_id(int(p["canon"]), p["clause"]) for p in partial],
            "This is a formalization gap recorded in coverage.json, not a gap in canon law.",
            "review/stage4/coverage.json", "", 3, 1, 3))
    if unresolved:
        rows.append(finding("B1-REGISTRY-001", "candidate", "registry_mapping",
            "Some declared coverage names do not resolve uniquely to current Lean heads",
            sorted({x["clause"] for x in unresolved}),
            "These are registry or generated-member mapping questions; no missing legal outcome follows.",
            f"{len(unresolved)} unresolved name claims", "", 2, 2, 1))
    if probe_status["status"] == "performed":
        proof = "research/book1/proofs/ResearchWitnesses.lean"
        rows.extend([
            finding("B1-MODEL-001", "verified", "model_counterexample",
                "C.119 default model can select an older finalist with no ballots cast",
                ["c119.maini1", "c176.main"],
                "A constructive Lean case has quorum and two candidates but empty ballots in all three rounds. The existing c.119 third-tie route yields a winner, which the c.176 wrapper accepts. This is a candidate model overacceptance, not a claim that canon law permits election without voting.",
                "constructive shared election case", proof, 5, 5, 4,
                "Three convoked and present electors; two listed candidates; all three ballot lists empty; older finalist has earlier birth instant; no contrary norm is supplied and the default-rule survey is set true; announced proclamation act is coherent."),
            finding("B1-READING-001", "conditional", "interpretive_overlap",
                "C.104 common-home readings differ on mixed home kinds",
                ["c104.main"],
                "A constructive shared spouse/place model has domicile for one spouse and quasi-domicile for the other. The either-kind reading holds at that place; the same-kind reading does not. Selection of a legal reading remains unresolved.",
                "explicit local PlaceFacts model", proof, 3, 3, 4,
                "One valid married pair at one instant and place; spouse one has domicile only; spouse two has quasi-domicile only."),
            finding("B1-INTERACTION-001", "conditional", "validity_interaction",
                "A shared same-round duplicate vote blocks the ordinary c.158 group route",
                ["c158.p2", "c168.main"],
                "The Lean result uses one coherent GroupPresentationElection case and its identified ballot round. It proves failure of that modeled route under two distinct acts in the same round, not universal invalidity under all contrary statutes.",
                "coherent case theorem; explicit duplicate-act premise", proof, 3, 2, 3,
                "One OrdinaryGroupCase; one voter has two distinct identified ballot acts in the same round."),
            finding("B1-PREREQ-001", "conditional", "prerequisite_unsatisfiable",
                "No quorum and a c.176 default election result cannot coexist in one case",
                ["c119.main", "c176.main"],
                "A Lean theorem proves the conjunction impossible for one ProclamationCase. This checks the formal prerequisites; it is not a broad legal contradiction search.",
                "same coherent proclamation case", proof, 3, 2, 3,
                "A single ProclamationCase with no c.119 quorum and an asserted c.176 default result."),
            finding("B1-REVERSAL-001", "verified", "bounded_shared_case_reversal",
                "One added ballot changes the demonstrated c.119/c.176 winner",
                ["c119.maini1", "c176.main"],
                "Constructive Lean cases share the same institution, election event, electors, candidates, birth facts, and coherent proclamation model. Adding one first-round ballot for the younger candidate changes the model's winner from the older candidate to the younger candidate, and excludes the older candidate after the change. This is a formal-model result, not a legal interpretation.",
                "two constructive shared cases differing by one ballot pair", proof, 4, 4, 4,
                "Three present electors; no contrary norm and a true default-rule survey; the first case has one younger-candidate ballot and empty later rounds; the second adds one younger-candidate first-round ballot. All other modeled facts are shared."),
            finding("B1-BOUNDARY-001", "verified", "bounded_count_gate",
                "One ballot changes the c.119 absolute-majority count gate at a boundary",
                ["c119.maini1"],
                "Finite search found adjacent counts; generated Lean arithmetic examples validate the gate only. No full election outcome is inferred from the count alone.",
                "electorate 1–8 exhaustive count search", "research/book1/proofs/GeneratedBoundaries.lean",
                2, 1, 3),
        ])
    return sorted(rows, key=lambda r: (-r["rank_score"], r["id"]))


def render_line_graph(nodes: list[str], edges: list[dict], out: Path) -> None:
    """Every clause is a point on one line; arc rise is proportional to index distance."""
    import html
    index = {node: i for i, node in enumerate(nodes)}
    gap, left, baseline, scale = 15, 50, 640, 2.3
    width = left * 2 + gap * (len(nodes) - 1)
    maximum = max((abs(index[e["source"]] - index[e["target"]]) for e in edges), default=0)
    baseline = max(baseline, int(scale * maximum) + 70)
    height = baseline + 100
    paths = []
    for e in edges:
        a, b = index[e["source"]], index[e["target"]]
        if a == b:
            continue
        x1, x2 = left + gap * a, left + gap * b
        rise = scale * abs(a - b)
        mid = (x1 + x2) / 2
        color = "#3567aa" if e["resolution"] == "exact_clause" else "#a87030"
        title = html.escape(f"{e['source']} → {e['target']} | {e['surface']} | {e['resolution']}")
        paths.append(f'<path d="M {x1} {baseline} Q {mid} {baseline - 2*rise:.1f} {x2} {baseline}" '
                     f'stroke="{color}" stroke-width="1.5" fill="none" opacity=".55"><title>{title}</title></path>')
    circles = []
    for node, i in index.items():
        x = left + gap * i
        circles.append(f'<circle cx="{x}" cy="{baseline}" r="3.4" fill="#1f2937">'
                       f'<title>{html.escape(node)}</title></circle>')
    labels = []
    for node, i in index.items():
        if node.endswith(".main") or i % 25 == 0:
            x = left + gap * i
            labels.append(f'<text x="{x}" y="{baseline+18}" font-size="9" '
                          f'text-anchor="middle" transform="rotate(45 {x} {baseline+18})">'
                          f'{html.escape(node)}</text>')
    svg = (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
           f'viewBox="0 0 {width} {height}" role="img" aria-label="Book I clause reference graph">'
           f'<rect width="100%" height="100%" fill="white"/>'
           f'<text x="20" y="26" font-size="18">Book I: 367 clauses and explicit Latin cross references</text>'
           f'<text x="20" y="44" font-size="12">Arc rise is proportional to clause-index distance. '
           f'Blue = exact clause; amber = canon anchor.</text>'
           + "".join(paths) + f'<line x1="{left}" y1="{baseline}" x2="{width-left}" y2="{baseline}" stroke="#111"/>'
           + "".join(circles) + "".join(labels) + "</svg>\n")
    out.write_text(svg, encoding="utf-8")
    (out.with_suffix(".html")).write_text(
        '<!doctype html><html><meta charset="utf-8"><title>Book I clause references</title>'
        '<style>body{font:14px system-ui;margin:20px} .view{overflow:auto;border:1px solid #ddd}'
        'svg{max-width:none}</style><h1>Book I clause reference graph</h1>'
        '<p>Hover over an arc or node for its source and target. Scroll horizontally to inspect all 367 clauses. '
        'A citation is not a legal prerequisite or contradiction.</p><div class="view">'
        + svg + '</div></html>\n', encoding="utf-8")


def report(summary: dict, findings: list[dict], dependencies: dict) -> str:
    counts = summary["counts"]
    lines = ["# Book I automated research report", "",
             "This run uses the local Latin witness inventory and substantive `CanonLaw/Stage4` declarations. "
             "Generated Boolean candidate rules are excluded from the model dependency graph. "
             "Neither source transcription nor current legislative applicability is certified.", "",
             "## Coverage and analyses", "",
             f"- Clauses: {counts['clauses']} across {counts['canons']} canons; "
             f"{counts['complete']} marked complete relative to local witnesses and {counts['partial']} partial.",
             f"- Explicit Latin references: {counts['internal_references']} within Book I, "
             f"{counts['external_references']} outside Book I, {counts['unresolved_references']} unresolved.",
             f"- Lean clause dependency edges: {counts['lean_clause_edges']}; "
             "these are mathematical constant uses, not legal prerequisites.",
             f"- Coverage declaration names unresolved after kernel/source lookup: "
             f"{counts['unresolved_registry_names']}.",
             f"- Stage 4 source heads not assigned by the coverage registry: "
             f"{counts['unregistered_stage4_source_declarations']}; "
             f"clauses with no registered theorem: {counts['clauses_without_registered_theorem']}. "
             "These are inventory questions, not legal gaps.",
             f"- Citation-linked interaction candidates: {counts['citation_linked_interaction_candidates']}; "
             f"parameterized or blocked interpretation entries: {counts['parameterized_or_blocked_interpretations']}.",
             f"- Bounded count transitions: {counts['bounded_cases']}; they check arithmetic gates only.", "",
             "Analyses actually performed or skipped are recorded in `summary.json` under `analyses`. "
             "General contradiction and prerequisite satisfiability search over arbitrary `Prop` models is skipped: "
             "closed-world Boolean assignment would be unsound here.", "",
             "## Dependency graph", "",
             f"Explicit-reference strongly connected components: {len(dependencies['reference_sccs'])}. "
             f"Lean-use components: {len(dependencies['lean_sccs'])}. "
             "Neither type of cycle is labeled a circular legal prerequisite. "
             "No legal-prerequisite edge was independently validated by this run.", "",
             "The [linear clause graph](dependency-line.html) places all 367 clauses on one line; "
             "each explicit internal reference is an arc whose rise is proportional to distance. "
             "Unqualified canon citations use a marked canon anchor rather than claiming a specific paragraph.", "",
             "`interaction-candidates.json` records name-based topic overlaps at cited edges. "
             "`outcome-coverage.json` separates model and proof gaps from legal gaps. "
             "`interpretations.json` records which choices were actually compared.", "",
             "## Ranked findings", "",
             "| ID | Status | Finding |", "|---|---|---|"]
    for f in findings:
        lines.append(f"| {f['id']} | {f['status']} | {f['title']} |")
    lines += ["", "## Limits", "",
              "- A Lean proof validates only its formal statement under its premises. It does not authenticate the local source or settle legal interpretation.",
              "- The bounded cases change count facts only; they do not establish full validity, permission, authority, or deadlines.",
              "- Missing proof or outcome coverage is a model question. It is not an identified gap in canon law.",
              "- Unknown evidence remains unknown; no negative fact is inferred from failure to prove a positive fact.",
              "- General SAT/SMT search, automatic legal conflict proof, and exhaustive statute-specific alternative selection are not implemented.", ""]
    return "\n".join(lines)


def analyze(*, skip_lean: bool = False, coverage_path: Path | None = None,
            witness_path: Path | None = None, output: Path = RESULTS) -> dict:
    initial_production = production_hashes()
    coverage_path = coverage_path or ROOT / "review" / "stage4" / "coverage.json"
    witness_path = witness_path or ROOT / "data" / "processed" / "reconciled-candidate-inventory.json"
    output.mkdir(parents=True, exist_ok=True)
    coverage, provisions, witness_by_key = load_inventory(coverage_path, witness_path)
    nodes = [clause_id(int(p["canon"]), p["clause"]) for p in provisions]
    references, external, unresolved_refs = textual_references(provisions, witness_by_key)
    scanned = source_declarations()
    names = {r["name"] for r in scanned} | {n for p in provisions for n in p.get("lean_declarations", [])}
    kernel, kernel_status = inspect_lean(names, skip_lean)
    resolved, unresolved_names = resolve_registry_names(provisions, scanned, kernel)
    direct, lean_edges = declaration_dependencies(resolved, kernel)
    reference_sccs = strongly_connected(nodes, references)
    lean_sccs = strongly_connected(nodes, lean_edges)
    cases = bounded_cases()
    probes = verify_probes(skip_lean, cases)
    findings = make_findings(probes, unresolved_names, provisions)
    by_source = Counter(r["source"] for r in references)
    by_dependency = Counter(e["source"] for e in lean_edges)
    coverage_rows = []
    for p in provisions:
        key = clause_id(int(p["canon"]), p["clause"])
        rows = resolved[key]
        names_here = [r["resolved_name"] for r in rows if r["resolved_name"]]
        kinds = Counter(r["kind"] for r in rows)
        provenance = p["source_provenance"]
        coverage_rows.append({"clause_id": key, "canon": p["canon"], "clause": p["clause"],
            "mathematical_status": p["mathematical_formalization"],
            "legislative_applicability": p["legislative_applicability"],
            "independent_legal_interpretation": p["independent_legal_interpretation"],
            "lean_module": p.get("lean_module") or "",
            "definitions": kinds["def"] + kinds["abbrev"] + kinds["opaque"],
            "predicate_families": sum(r["proposition_family"] is True for r in rows),
            "proposition_statements": sum(r["proposition_statement"] is True for r in rows),
            "structures_and_inductives": kinds["structure"] + kinds["inductive"],
            "theorems": kinds["theorem"] + kinds["lemma"],
            "kernel_members": kinds["kernel_member"],
            "unresolved_declaration_names": sum(r["resolution"] == "unresolved_registry_name" for r in rows),
            "declaration_names": json.dumps([r["claimed_name"] for r in rows], ensure_ascii=False),
            "resolved_declaration_names": json.dumps(names_here, ensure_ascii=False),
            "syntactic_interaction_signals": ";".join(signals(names_here)),
            "internal_latin_references": by_source[key],
            "lean_constant_dependency_edges": by_dependency[key],
            "latin_source_span": json.dumps(provenance.get("latin_source_span"), ensure_ascii=False),
            "english_source_span": json.dumps(provenance.get("english_source_span"), ensure_ascii=False),
            "alignment_status": provenance.get("alignment_status"),
            "english_language_status": provenance.get("english_language_status"),
            "interpretive_blocker": p.get("interpretive_blocker") or "",
            "parameterized_choice": p.get("parameterized_interpretive_choice") or ""})
    write_csv(output / "coverage.csv", coverage_rows, list(coverage_rows[0]))
    write_csv(output / "findings.csv", findings,
              ["id", "status", "category", "title", "clauses", "canons", "description",
               "evidence", "proof", "premises", "importance", "novelty", "interacting_canons",
               "verification_strength", "rank_score"])
    dependencies = {"nodes": nodes, "latin_reference_edges": references,
        "external_latin_references": external, "unresolved_latin_references": unresolved_refs,
        "lean_constant_edges": direct, "lean_clause_edges": lean_edges,
        "reference_sccs": reference_sccs, "lean_sccs": lean_sccs,
        "validated_legal_prerequisite_edges": [],
        "potential_circular_legal_prerequisites": [],
        "warning": "Reference and constant-use cycles are not legal contradictions or validated prerequisites."}
    write_json(output / "dependencies.json", dependencies)
    write_json(output / "declaration-inventory.json", resolved)
    assigned = {r["resolved_name"] for rows in resolved.values() for r in rows
                if r["resolved_name"]}
    unregistered = [r for r in scanned if r["name"] not in assigned]
    write_json(output / "unregistered-stage4-declarations.json", unregistered)
    clause_inventory = {}
    reference_by_source = defaultdict(list)
    dependency_by_source = defaultdict(list)
    for edge in references:
        reference_by_source[edge["source"]].append(edge)
    for edge in lean_edges:
        dependency_by_source[edge["source"]].append(edge)
    for p in provisions:
        key = clause_id(int(p["canon"]), p["clause"])
        clause_inventory[key] = {
            "canon": p["canon"], "clause": p["clause"],
            "mathematical_status": p["mathematical_formalization"],
            "legislative_applicability": p["legislative_applicability"],
            "independent_legal_interpretation": p["independent_legal_interpretation"],
            "source_provenance": p["source_provenance"],
            "lean_module": p.get("lean_module"),
            "supporting_lean_modules": p.get("supporting_lean_modules", []),
            "declarations": resolved[key],
            "latin_references": reference_by_source[key],
            "lean_constant_clause_dependencies": dependency_by_source[key],
            "interpretive_blocker": p.get("interpretive_blocker"),
            "parameterized_interpretive_choice": p.get("parameterized_interpretive_choice")}
    write_json(output / "clause-inventory.json", clause_inventory)
    signal_by_clause = {row["clause_id"]: row["syntactic_interaction_signals"].split(";")
                        if row["syntactic_interaction_signals"] else []
                        for row in coverage_rows}
    interaction_candidates = [{"source": e["source"], "target": e["target"],
        "source_signals": signal_by_clause[e["source"]],
        "target_signals": signal_by_clause[e["target"]],
        "reference": e["surface"], "status": "candidate",
        "basis": "explicit Latin reference plus declaration-name signals; no deontic conclusion"}
        for e in references if signal_by_clause[e["source"]] and
        signal_by_clause[e["target"]] and e["source"] != e["target"]]
    write_json(output / "interaction-candidates.json", interaction_candidates)
    outcome_coverage = {
        "incomplete_models": [{"clause": clause_id(int(p["canon"]), p["clause"]),
            "status": p["mathematical_formalization"],
            "specific_blocker": p.get("interpretive_blocker")}
            for p in provisions if p["mathematical_formalization"] !=
            "complete_relative_to_local_witness"],
        "clauses_without_registered_theorem": [row["clause_id"] for row in coverage_rows
            if row["theorems"] == 0],
        "unregistered_stage4_declarations": [r["name"] for r in unregistered],
        "unresolved_registry_claims": unresolved_names,
        "legal_gap_claims": [],
        "rule": "Missing model or proof coverage is not a legal gap."}
    write_json(output / "outcome-coverage.json", outcome_coverage)
    interpretation_choices = [{"clause": clause_id(int(p["canon"]), p["clause"]),
        "choice": p.get("parameterized_interpretive_choice"),
        "blocker": p.get("interpretive_blocker"),
        "outcome_comparison": "performed_constructive_lean_probe" if
            (int(p["canon"]), p["clause"]) == (104, "main") else "not_performed"}
        for p in provisions if p.get("parameterized_interpretive_choice") or
        p.get("interpretive_blocker")]
    write_json(output / "interpretations.json", interpretation_choices)
    render_line_graph(nodes, references, output / "dependency-line.svg")
    complete = sum(p["mathematical_formalization"] == "complete_relative_to_local_witness" for p in provisions)
    summary = {"scope": "Book I, canons 1–203", "source_certification": coverage.get("source_certification"),
        "inputs": {"coverage": path_label(coverage_path), "coverage_sha256": sha256(coverage_path),
                   "latin_witness": path_label(witness_path), "latin_witness_sha256": sha256(witness_path)},
        "counts": {"canons": 203, "clauses": len(nodes), "complete": complete,
                   "partial": len(nodes) - complete,
                   "internal_references": len(references), "external_references": len(external),
                   "unresolved_references": len(unresolved_refs),
                   "lean_source_declarations": len(scanned), "lean_clause_edges": len(lean_edges),
                   "unregistered_stage4_source_declarations": len(unregistered),
                   "clauses_without_registered_theorem": sum(r["theorems"] == 0 for r in coverage_rows),
                   "citation_linked_interaction_candidates": len(interaction_candidates),
                   "parameterized_or_blocked_interpretations": len(interpretation_choices),
                   "reference_sccs": len(reference_sccs), "lean_sccs": len(lean_sccs),
                   "unresolved_registry_names": len(unresolved_names),
                   "bounded_cases": len(cases), "findings": len(findings)},
        "analyses": {"coverage_enumeration": "performed",
                     "latin_reference_parse": "performed",
                     "lean_constant_dependencies": kernel_status,
                     "graph_scc": "performed for textual and mathematical edges; no legal-prerequisite inference",
                     "incompatible_conclusions": "constructive c.104 reading comparison and model counterexample only; general search skipped because arbitrary Prop premises are not jointly established facts",
                     "prerequisite_satisfiability": "same-case c.119/c.176 Lean impossibility probe; general SAT search skipped for the same reason",
                     "outcome_coverage": "model and theorem gaps recorded in outcome-coverage.json; substantive legal gaps not inferred",
                     "norm_interactions": "citation-linked name signals in interaction-candidates.json plus shared-case Lean probes; no automatic deontic judgment",
                     "bounded_hypotheticals": "finite count gates plus a constructive one-ballot c.119/c.176 winner change",
                     "lean_proofs": probes,
                     "interpretive_comparison": "c.104 explicit two-reading Lean model; other choices inventoried but outcome comparison skipped",
                     "ranking": "performed for recorded findings only"},
        "model_boundary": "Substantive Stage4 declarations only; older generated Boolean candidate rules excluded.",
        "finding_statuses": dict(Counter(f["status"] for f in findings)),
        "bounded_cases": cases,
        "unresolved_registry_claims": unresolved_names}
    if production_hashes() != initial_production:
        raise RuntimeError("analysis modified production Lean source")
    summary["production_lean_unchanged"] = True
    write_json(output / "summary.json", summary)
    (output / "report.md").write_text(report(summary, findings, dependencies), encoding="utf-8")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-lean", action="store_true",
                        help="Inventory and graph only; mark Lean checks skipped")
    parser.add_argument("--coverage", type=Path)
    parser.add_argument("--witness", type=Path)
    args = parser.parse_args()
    summary = analyze(skip_lean=args.skip_lean, coverage_path=args.coverage,
                      witness_path=args.witness)
    print(json.dumps({"counts": summary["counts"],
                      "results": str(RESULTS.relative_to(ROOT))}, ensure_ascii=False))


if __name__ == "__main__":
    main()
