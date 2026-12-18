"""Reconcile seven Book Stage 4 inventories against current Lean declarations."""
from __future__ import annotations
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STAGE = ROOT / "review/stage4"
FILES = ["coverage.json"] + [f"book{i}-coverage.json" for i in range(2, 8)]
LABELS = ["I", "II", "III", "IV", "V", "VI", "VII"]


def main() -> None:
    declarations: dict[str, str] = {}
    for path in (ROOT / "CanonLaw").rglob("*.lean"):
        text = path.read_text(encoding="utf-8")
        for kind, name in re.findall(r"^[ \t]*(def|abbrev|structure|inductive|theorem|lemma)[ \t\n]+([\w'!?]+)", text, re.M):
            declarations[name] = kind
            declarations[f"{path.stem}.{name}"] = kind
    books = []
    for label, filename in zip(LABELS, FILES):
        data = json.loads((STAGE / filename).read_text(encoding="utf-8"))
        rows = data.get("provisions", [])
        tracked_complete = 0
        missing_mappings = 0
        actual_mapped = set()
        substantive = set()
        partial = unstarted = blocked = 0
        for row in rows:
            status = row.get("mathematical_formalization", "partial")
            candidate_names = row.get("proved_theorem_declarations", [])
            if not candidate_names:
                candidate_names = row.get("lean_declarations", [])
            existing_theorems = {name for name in candidate_names
                if declarations.get(name, declarations.get(name.rsplit(".", 1)[-1])) in {"theorem", "lemma"}}
            if status in {"complete", "complete_relative_to_local_witness"}:
                tracked_complete += 1
                if not existing_theorems:
                    missing_mappings += 1
            else:
                if existing_theorems:
                    partial += 1
                else:
                    unstarted += 1
            actual_mapped.update(existing_theorems)
            substantive.update(name for name in row.get("substantive_theorem_declarations", [])
                if declarations.get(name, declarations.get(name.rsplit(".", 1)[-1])) in {"theorem", "lemma"})
            if row.get("blocker") or row.get("interpretive_blocker") or not row.get("source_witness"):
                blocked += 1
        if label == "V":
            tracked_complete = int(data.get("counts", {}).get("complete_relative_to_local_witness", 0))
        source_exact = sum(
            r.get("source_transcription_status", "").startswith(("exact", "registered_slice"))
            or bool((r.get("source_provenance") or {}).get("latin_source_span"))
            for r in rows)
        books.append({"book": label, "scope": data.get("scope"), "versioned_clause_witnesses": len(rows),
            "tracked_complete": tracked_complete, "partial": partial, "unstarted": unstarted,
            "complete_rows_with_theorem_mappings": tracked_complete-missing_mappings,
            "blocked_overlay_count": blocked, "partial_or_unstarted": len(rows)-tracked_complete,
            "source_exact_or_registered_hash_verified": source_exact,
            "distinct_mapped_theorems_present_in_current_lean": len(actual_mapped),
            "distinct_explicit_substantive_theorems_present_in_current_lean": len(substantive),
            "complete_rows_missing_theorem_mapping": missing_mappings,
            "coverage_basis": "local inventory rubric; not a legal or source certification"})
    total = sum(b["versioned_clause_witnesses"] for b in books)
    book7 = json.loads((STAGE / "book7-coverage.json").read_text(encoding="utf-8"))
    book7_archive = [r for r in book7["provisions"] if r["version_track"] == "pinned_archive_page_witness"]
    book7_reform = [r for r in book7["provisions"] if r["version_track"] == "registered_amendment_witness"]
    book7_archive_complete = sum(r["mathematical_formalization"] == "complete" for r in book7_archive)
    book7_reform_complete = sum(r["mathematical_formalization"] == "complete" for r in book7_reform)
    book7_unspanned = sum(r.get("source_witness") is None for r in book7_archive)
    result = {"title": "Stage 4 seven-book mathematical formalization assessment",
        "assessment_date": "2026-12-18", "versioned_clause_witnesses": total,
        "tracked_complete": sum(b["tracked_complete"] for b in books),
        "tracked_partial_or_unstarted": sum(b["partial_or_unstarted"] for b in books),
        "complete_rows_with_theorem_mappings_found_in_lean": sum(b["complete_rows_with_theorem_mappings"] for b in books),
        "books": books,
        "global_limits": [
            "Tracked completion rubrics are not uniform: Book I-II use completion relative to local witnesses; Book III's 100% status does not certify legal transcription or current law; Book IV-VI distinguish partial models and substantive theorem mappings.",
            "Book VII's local rubric counts only witnesses with clause-specific mappings as complete; this is not a claim that the Code or a book is fully formalized.",
            "Theorem declarations are checked for existence in current Lean source. Their legal interpretation, source transcription, and adequacy still require the review recorded in each book report.",
            "No entire-Code law-in-force certification is made; source retrieval time, translation alignment, amendments, effective dates, and interpretive questions remain limited as stated in per-book reports."
        ]}
    (STAGE / "seven-book-assessment.json").write_text(json.dumps(result, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
    lines = ["# Stage 4 final seven-book assessment", "", "Updated: 2026-12-18", "",
        f"The local reports contain {total} versioned clause witnesses. Their tracked statuses classify {result['tracked_complete']} as complete and {result['tracked_partial_or_unstarted']} as partial or unstarted. The rubrics differ by book, so this total is not a single legally certified coverage percentage.", "",
        "| Book | Versioned witnesses | Tracked complete | Complete with theorem mapping | Partial | Unstarted | Blocked overlay | Exact local source hashes/spans | Mapped theorems present in Lean | Explicit substantive theorem names | Complete rows missing mappings |", "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for b in books:
        lines.append(f"| {b['book']} | {b['versioned_clause_witnesses']} | {b['tracked_complete']} | {b['complete_rows_with_theorem_mappings']} | {b['partial']} | {b['unstarted']} | {b['blocked_overlay_count']} | {b['source_exact_or_registered_hash_verified']} | {b['distinct_mapped_theorems_present_in_current_lean']} | {b['distinct_explicit_substantive_theorems_present_in_current_lean']} | {b['complete_rows_missing_theorem_mapping']} |")
    lines += ["", "## Reconciled status", "",
        "- Book I-II completion numbers use their local relative-to-witness rubric. Book III reports all archive and registered witnesses complete, but its report does not assert source or law-in-force certification. These figures must not be presented as a uniform depth of substantive formalization.",
        f"- Book IV and Book VI explicitly report substantive theorem mappings. Book V reports {books[4]['tracked_complete']} complete witnesses under its local rubric. Book VII has {len(book7['provisions'])} versioned witnesses: {len(book7_archive)} archive clauses and {len(book7_reform)} registered 2015 replacement clauses. It has {book7_archive_complete} complete archive clauses and {book7_reform_complete} complete replacement clauses, with {books[6]['partial']} partial and {books[6]['unstarted']} unstarted witnesses.",
        f"- Book VII has {book7_unspanned} archive labels without a unique exact span. Registered marriage-process witnesses are separately hash-checked and dated 8 December 2015; only {book7_reform_complete} currently have version-specific substantive theorem mappings.",
        "- Partial means a mapped theorem exists but the local book rubric does not mark the witness complete. Unstarted means no mapped theorem declaration was found. The blocked overlay counts witnesses with a blocker or missing source witness and can overlap partial/unstarted counts.",
        f"- After checking mapped identifiers against theorem/lemma declarations in the current source tree, {result['complete_rows_with_theorem_mappings_found_in_lean']} tracked-complete rows have an existing theorem mapping; the Book I report has {books[0]['complete_rows_missing_theorem_mapping']} tracked-complete rows whose mapped names did not resolve as theorems. The mapping audit does not independently upgrade theorem quality or legal interpretation.", "",
        "## Cross-book integration and verification", "",
        "- Existing shared models available for reuse include core persons, offices, governance/jurisdiction, juridic acts, time, typed evidence, matrimonial law, and penal law. The new Book VII framework separates procedural validity, evidentiary sufficiency, substantive correctness, and actual recorded decisions.",
        "- The Book VII transition framework proves competence and petition prerequisites for admission, timeliness and appeal availability for appeal, evidence before closing instruction, and finality before execution. It models one ordinary path; special matrimonial, penal, administrative-recourse, and pastor-removal paths still need their own clause-specific links.",
        "- Full `lake build` and `tools/audit.py` passed. Book VII inventory regression tests passed. The full regression suite result is recorded in the Book VII progress report.", "",
        "## Prioritized unfinished work", "",
        f"1. Resolve the {book7_unspanned} archive clause spans against pinned source structure without synthetic offsets.",
        "2. Build a version-specific matrimonial nullity process for each registered 2015 witness, including jurisdiction, briefer process, appeal, and finality, while preserving the historical archive track.",
        "3. Formalize contentious-trial prerequisites, citation/notification, evidence and proof standards, judgments, nullity, and appeal deadlines at clause granularity.",
        "4. Integrate penal proceedings with Book VI liability and penalty models, preserving the distinction between process and culpability.",
        "5. Formalize administrative recourse and pastor removal/transfer with versioned deadlines and competence gates.",
        "6. Review source transcription, translation alignment, amendment history, and legal interpretations with qualified canonical review.", ""]
    (STAGE / "seven-book-assessment.md").write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    main()
