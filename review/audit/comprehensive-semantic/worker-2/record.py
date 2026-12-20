"""Append one manually assessed provision and checkpoint its verified prefix."""
from __future__ import annotations

from collections import Counter
import hashlib
import json
from pathlib import Path
import shutil
import sys
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parents[4]
MAIN = ROOT.parent / "Canon"
REL = Path("review/audit/comprehensive-semantic")
HERE = ROOT / REL / "worker-2"
MIRROR = MAIN / REL / "worker-2"
sys.path.insert(0, str(ROOT / "tools"))
from source_parser import normalize
from bs4 import BeautifulSoup

def load(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))

def save(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temporary.replace(path)


manifest_path = MAIN / REL / "assignments-v2.json"
manifest = load(manifest_path)
assert manifest["generation"] == "six-worker-v2-20261220"
assert hashlib.sha256(manifest_path.read_bytes()).hexdigest() == "ed9f324238bef117a4c2e49fc2c0aade1ea435747fe3c313aead990942835a33"
inventory_path = MAIN / REL / "inventory.json"
assert hashlib.sha256(inventory_path.read_bytes()).hexdigest() == manifest["inventory_sha256"]
inventory = {r["stable_id"]: r for r in load(inventory_path)["provisions"]}
assignment = next(w for w in manifest["workers"] if w["worker"] == 2)
ROWS = [inventory[stable_id] for stable_id in assignment["provision_ids"]]
assert len(ROWS) == assignment["count"] == 796
SOURCES = {s["url"]: s for s in load(ROOT / "data/processed/sources.json")}

def witness(row, source_field, text_field):
    witness = row.get(source_field)
    if not witness:
        return {"status": "unavailable"}
    if witness.get("coordinate") != "normalized_page_text":
        return {"status": "requires separate registered source verification", "witness": witness}
    source = SOURCES[witness["source_url"]]
    raw = (MAIN / source["cache"]).read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    page = normalize(BeautifulSoup(raw.decode("windows-1252", errors="replace"), "html.parser").get_text(" ", strip=True))
    excerpt = page[witness["start"]:witness["end"]]
    verified = (digest == witness["source_sha256"] and excerpt == row[text_field]
                and hashlib.sha256(excerpt.encode()).hexdigest() == witness["clause_text_sha256"])
    return {"status": "exact pinned source witness verified" if verified else "source witness mismatch",
            "url": witness["source_url"], "cache": source["cache"], "raw_sha256": digest,
            "clause_sha256": hashlib.sha256(excerpt.encode()).hexdigest(),
            "span": [witness["start"], witness["end"]], "excerpt": excerpt}


def next_row():
    journal = HERE / "assessments.jsonl"
    assessments = [json.loads(line) for line in journal.read_text(encoding="utf-8").splitlines()] if journal.exists() else []
    assert [r["stable_id"] for r in assessments] == [r["stable_id"] for r in ROWS[:len(assessments)]]
    return assessments, ROWS[len(assessments)]


def main():
    assessments, row = next_row()
    latin = witness(row, "source_witness", "latin_text")
    english = witness(row, "translation_witness", "english_text")
    if len(sys.argv) == 1:
        print(json.dumps({"index": len(assessments) + 1, "row": row, "latin_verification": latin,
                          "english_verification": english}, ensure_ascii=False, indent=2))
        return
    record = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8-sig"))
    assert record["stable_id"] == row["stable_id"], "Assessment must match next assigned row"
    for field in ("meaning", "comparison", "counterexample", "initial_severity", "final_severity",
                  "corrected", "repair", "regression", "verification", "unresolved_reason"):
        assert field in record, f"Missing field: {field}"
    allowed = {"PASS", "MINOR", "MAJOR", "CRITICAL", "UNRESOLVED"}
    assert record["initial_severity"] in allowed and record["final_severity"] in allowed
    if record["final_severity"] == "UNRESOLVED":
        for field in ("unresolved_reason", "specific_reason", "supporting_evidence", "attempted_repairs", "recommended_resolution"):
            assert record.get(field), f"Missing unresolved field: {field}"
    if record["corrected"]:
        record.setdefault("repair_id", f"W2-c{row['canon']}-{row['clause']}")
    record.update(canon=row["canon"], clause=row["clause"], book=row["book"], worker=2,
                  version_track=row["version_track"], latin=latin, english=english,
                  translation_status=row.get("english_language_status"), mapping=row["lean_declarations"],
                  module=row["lean_module"], timestamp=datetime.now(timezone.utc).isoformat(),
                  law_in_force_certified=False)
    if latin["status"] != "exact pinned source witness verified":
        assert record.get("registered_source_evidence") or record["final_severity"] == "UNRESOLVED"
    journal = HERE / "assessments.jsonl"
    with journal.open("a", encoding="utf-8") as f:
        f.write(json.dumps(record, ensure_ascii=False) + "\n")
        f.flush()
    assessments.append(record)
    checkpoint = load(HERE / "checkpoint.json") if (HERE / "checkpoint.json").exists() else load(MIRROR / "checkpoint.json")
    done = len(assessments)
    checkpoint.update(completed=done, next_id=ROWS[done]["stable_id"] if done < len(ROWS) else None,
                      updated_at=record["timestamp"], assigned=len(ROWS),
                      assignment_generation=manifest["generation"])
    save(HERE / "checkpoint.json", checkpoint)
    initial = Counter(r["initial_severity"] for r in assessments)
    final = Counter(r["final_severity"] for r in assessments)
    (HERE / "progress.md").write_text(
        f"# Worker 2\n\n{done}/{len(ROWS)} individually assessed.\n\n"
        f"Initial grades: {dict(initial)}.\n\nFinal grades: {dict(final)}.\n\n"
        f"Corrections: {sum(r['corrected'] for r in assessments)}.\n\n"
        f"Unresolved: {final['UNRESOLVED']}.\n\nNext: {checkpoint['next_id']}.\n", encoding="utf-8")
    for name in ("assessments.jsonl", "checkpoint.json", "progress.md", "Regression.lean"):
        p = HERE / name
        if p.exists():
            tmp = MIRROR / (name + ".tmp")
            shutil.copyfile(p, tmp)
            tmp.replace(MIRROR / name)
    print(f"Recorded {done}/{len(ROWS)}: {record['stable_id']}; next {checkpoint['next_id']}")

if __name__ == "__main__":
    main()
