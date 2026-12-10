"""Deterministic structural analysis; all findings are review candidates."""
from __future__ import annotations

import csv
import json
import re
from collections import Counter, defaultdict
from pathlib import Path

from ingest import ROOT, refs
from versions import ledger

RESULTS = ROOT / "results"


def components(graph: dict[str, set[str]]) -> list[list[str]]:
    index = 0
    stack: list[str] = []
    on_stack: set[str] = set()
    indices: dict[str, int] = {}
    low: dict[str, int] = {}
    output: list[list[str]] = []

    def visit(node: str) -> None:
        nonlocal index
        indices[node] = low[node] = index
        index += 1
        stack.append(node)
        on_stack.add(node)
        for neighbor in sorted(graph[node], key=int):
            if neighbor not in indices:
                visit(neighbor)
                low[node] = min(low[node], low[neighbor])
            elif neighbor in on_stack:
                low[node] = min(low[node], indices[neighbor])
        if low[node] == indices[node]:
            group = []
            while True:
                member = stack.pop()
                on_stack.remove(member)
                group.append(member)
                if member == node:
                    break
            output.append(sorted(group, key=int))

    for node in sorted(graph, key=int):
        if node not in indices:
            visit(node)
    return output


def analyze(corpus: dict) -> dict:
    canons = corpus["canons"]
    by_id = {c["id"]: c for c in canons}
    if len(by_id) != len(canons):
        raise ValueError("Duplicate canon identifier")
    graph: dict[str, set[str]] = {c["id"]: set() for c in canons}
    edges = []
    external_mentions = []
    findings = []
    known_amended = {str(n) for entry in ledger()['reviewed_instruments'] for n in entry['affected_cic_canons']}
    for canon in canons:
        source = canon["id"]
        seen = set()
        for language in ("latin", "english"):
            edition = canon[language]
            if not edition or not edition["text"]:
                continue
            external_patterns = {
                "particular_law": r"\b(?:ius particulare|lex particularis|particular law)\b",
                "liturgical_law": r"\b(?:leges liturgicae|liturgical laws?)\b",
                "civil_law": r"\b(?:lex civilis|leges civiles|civil law)\b",
                "eastern_code": r"\b(?:Codex Canonum Ecclesiarum Orientalium|CCEO)\b",
            }
            for kind, pattern in external_patterns.items():
                for match in re.finditer(pattern, edition["text"], re.I):
                    external_mentions.append({"canon": source, "language": language, "kind": kind,
                                              "surface": match.group(0), "source_url": edition["url"],
                                              "classification": "textual_mention_not_resolved_citation"})
            for ref in refs(edition["text"]):
                key = (ref["target"], ref["paragraph"], ref.get("item"), language, ref["surface"], ref['source_span']['start'])
                if key in seen:
                    continue
                seen.add(key)
                target = ref["target"]
                status = "unresolved_reference_syntax" if ref['parse_status']!='parsed' else "exists" if target in by_id else "missing_canon"
                if status == "exists" and ref["paragraph"]:
                    prefix = "p" + ref["paragraph"]
                    if not any(q["id"] == prefix or q["id"].startswith(prefix + "i") for q in by_id[target]["clauses"]):
                        status = "missing_paragraph_candidate"
                if status == "exists" and ref.get("item"):
                    suffix='i'+ref['item']
                    expected=('p'+ref['paragraph']+suffix) if ref['paragraph'] else None
                    if not any(q['id']==expected or (expected is None and q['id'].endswith(suffix)) for q in by_id[target]['clauses']):
                        status='missing_item_candidate'
                if status == "exists" and target in known_amended:
                    status = "exists_amendment_review_required"
                edge = {"source": source, "target": target, "paragraph": ref["paragraph"], "item":ref.get("item"),
                        "parse_status":ref['parse_status'], "source_span":ref['source_span'],"language": language,
                        "surface": ref["surface"], "status": status, "source_url": edition["url"]}
                edges.append(edge)
                if target in by_id and status!='unresolved_reference_syntax':
                    graph[source].add(target)
                if status.startswith("missing") or status=='unresolved_reference_syntax':
                    finding_id = f"REF-{len(findings)+1:05d}"
                    findings.append({"id": finding_id, "category": status, "canons": [source, target],
                                     "source_text": edition["text"], "source_urls": [edition["url"]],
                                     "formal_representations": [f"CanonRef {source} → {target}"],
                                     "detection_rule": "explicit_citation_target_check",
                                     "potential_exceptions": ["historical or external legislation", "citation parser ambiguity"],
                                     "required_assumptions": ["Vatican source edition is correctly parsed"],
                                     "preliminary_explanation": f"Citation {ref['surface']} has status {status} in the parsed corpus.",
                                     "remaining_uncertainties": ["law-in-force amendment reconciliation pending"],
                                     "evidence_kind": "mechanical_candidate_not_proved"})
    for canon in canons:
        numbers = sorted({int(re.match(r"p(\d+)", clause["id"]).group(1)) for clause in canon["clauses"] if re.match(r"p\d+", clause["id"])})
        has_explicit_first = bool(re.match(r"^§\s*1\s*\.", canon["latin"]["text"]))
        gaps = [n for n in range(1, max(numbers)) if n not in numbers] if numbers and has_explicit_first else []
        if gaps:
            findings.append({"id": f"NUM-{canon['id']}", "category": "missing_subdivision_candidate",
                             "canons": [canon["id"]], "source_text": canon["latin"]["text"],
                             "source_urls": [canon["latin"]["url"]],
                             "formal_representations": [f"paragraph identifiers: {numbers}"],
                             "detection_rule": "nonconsecutive_paragraph_designations",
                             "potential_exceptions": ["source formatting or parser error"],
                             "required_assumptions": ["paragraph markers parsed correctly"],
                             "preliminary_explanation": f"Paragraph numbers {gaps} are absent from extracted clauses.",
                             "remaining_uncertainties": ["manual source inspection needed"],
                             "evidence_kind": "mechanical_candidate_not_proved"})
        if canon["english_translation_status"] in {"earlier_version_English", "mixed_or_untranslated_English", "unavailable_in_source_page"}:
            findings.append({"id": f"TRANS-{canon['id']}", "category": "translation_version_review",
                             "canons": [canon["id"]], "source_text": canon["latin"]["text"],
                             "source_urls": [canon["latin"]["url"], canon["english"]["url"]],
                             "formal_representations": ["structural source edition only"],
                             "detection_rule": "marked_new_Latin_vs_English_selection",
                             "potential_exceptions": ["later translation may exist outside linked page"],
                             "required_assumptions": [],
                             "preliminary_explanation": canon["english_translation_status"],
                             "remaining_uncertainties": ["translation currency and amendment effective date"],
                             "evidence_kind": "source_comparison_candidate_not_proved"})
    comps = components(graph)
    cycles = [g for g in comps if len(g) > 1 or (len(g) == 1 and g[0] in graph[g[0]])]
    for i, group in enumerate(cycles, 1):
        findings.append({"id": f"CYCLE-{i:03d}", "category": "circular_reference_not_contradiction",
                         "canons": group, "source_text": "\n".join(by_id[n]["latin"]["text"] for n in group),
                         "source_urls": sorted({by_id[n]["latin"]["url"] for n in group}),
                         "formal_representations": [f"dependency SCC: {group}"],
                         "detection_rule": "tarjan_strongly_connected_components",
                         "potential_exceptions": ["ordinary mutual citation does not imply a circular definition"],
                         "required_assumptions": ["explicit citations parsed correctly"],
                         "preliminary_explanation": "These canons form a directed citation cycle.",
                         "remaining_uncertainties": ["whether the cycle has semantic significance"],
                         "evidence_kind": "graph_candidate_not_proved"})
    registry=json.loads((ROOT/'data/formalization_registry.json').read_text(encoding='utf-8'))
    fragments=[]
    for fragment in registry['fragments']:
        if fragment['canon'] not in by_id:continue
        if fragment['source_provision'] not in {q['id'] for q in by_id[fragment['canon']]['clauses']}:
            raise ValueError(f'Registered source provision absent: {fragment["id"]}')
        lean=(ROOT/fragment['lean_file']).read_text(encoding='utf-8')
        for name in fragment['declarations']:
            if not re.search(r'\b(?:def|theorem|lemma)\s+'+re.escape(name)+r'\b',lean):
                raise ValueError(f'Registered declaration absent: {name}')
        fragments.append(fragment)
    semantic_canons={f['canon'] for f in fragments}
    counts = Counter(e["status"] for e in edges)
    stats = {"canons": len(canons), "latin_canons": sum(c["latin"] is not None and c["latin"]["text"] is not None for c in canons),
             "english_canons": sum(c["english"] is not None and c["english"]["text"] is not None for c in canons),
             "clauses": sum(len(c["clauses"]) for c in canons),
             "structural_canons": len(canons), "preliminary_semantic_canons": len(semantic_canons),
             "partial_semantic_canons":len(semantic_canons), "fully_semantic_canons":0,
             "semantic_fragments":len(fragments),
             "elementary_verified_canons":len({f['canon'] for f in fragments if f['proof_class'].startswith('elementary')}),
             "mechanically_verified_semantic_canons": len({f['canon'] for f in fragments if f['substantive_legal_verification']}), "reference_mentions": len(edges),
             "external_legal_mentions": len(external_mentions),
             "distinct_dependency_edges": sum(len(v) for v in graph.values()),
             "reference_status": dict(sorted(counts.items())), "scc_count": len(comps),
             "cyclic_scc_count": len(cycles), "candidate_findings": len(findings),
             "snapshot_verified": corpus["snapshot_verified"]}
    return {"stats": stats, "edges": edges, "external_mentions": external_mentions,
            "components": comps, "cycles": cycles, "findings": findings}


def write(result: dict) -> None:
    RESULTS.mkdir(parents=True, exist_ok=True)
    for name, value in (("coverage.json", result["stats"]), ("references.json", result["edges"]),
                        ("external_mentions.json", result["external_mentions"]),
                        ("scc.json", result["components"]), ("cycles.json", result["cycles"]),
                        ("candidates.json", result["findings"])):
        (RESULTS / name).write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    with (RESULTS / "candidates.csv").open("w", newline="", encoding="utf-8") as out:
        writer = csv.DictWriter(out, fieldnames=list(result["findings"][0]) if result["findings"] else ["id", "category"])
        writer.writeheader()
        for row in result["findings"]:
            writer.writerow({key: json.dumps(value, ensure_ascii=False) if isinstance(value, list) else value for key, value in row.items()})
    lines = ["digraph CanonReferences {"]
    for e in sorted({(e["source"], e["target"]) for e in result["edges"] if e["target"] and e["target"].isdigit() and e["status"] != "missing_canon"}, key=lambda pair: tuple(map(int, pair))):
        lines.append(f'  "{e[0]}" -> "{e[1]}";')
    lines.append("}")
    (RESULTS / "dependencies.dot").write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    data = json.loads((ROOT / "data/processed/corpus.json").read_text(encoding="utf-8"))
    result = analyze(data)
    write(result)
    print(json.dumps(result["stats"], indent=2))
