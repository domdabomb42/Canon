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
from edition_registry import normalize as normalize_registered

def load(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))

def save(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temporary.replace(path)


ROWS = [r for r in load(MAIN / REL / "inventory.json")["provisions"] if r["worker"] == 2]
SOURCES = {s["url"]: s for s in load(ROOT / "data/processed/sources.json")}

def registered_witness(row, source_field, text_field, expected):
    registry = load(ROOT / "data/editions/registry.json")
    version_id = row["source_version"]["id"]
    version = next(v for v in registry["versions"] if v["id"] == version_id)
    language = "la" if source_field == "source_witness" else "en"
    witness = next((w for w in version["witnesses"] if w["language"] == language), None)
    if witness is None:
        return {"status": "registered translation unavailable", "witness": expected}
    source = registry["sources"][witness["source_id"]]
    raw = (MAIN / source["cache_path"]).read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    blocks = [normalize_registered(block.get_text(" ", strip=True)) for block in
              BeautifulSoup(raw.decode(source["encoding"]), "html.parser").select(source.get("block_selector", "p"))]
    slices = []
    positions = []
    offset = 0
    valid = digest == source["sha256"] == expected["source_sha256"]
    for span in witness["slices"]:
        piece = blocks[span["paragraph_index"]][span["start"]:span["end"]]
        valid = valid and hashlib.sha256(piece.encode()).hexdigest() == span["sha256"]
        slices.append(piece)
        positions.append((offset, offset + len(piece), span))
        offset += len(piece) + 1
    registered_text = " ".join(slices)
    valid = valid and hashlib.sha256(registered_text.encode()).hexdigest() == witness["text_sha256"]
    clause = row.get(text_field)
    if not clause:
        return {"status": "registered translation unavailable", "witness": expected}
    start = registered_text.find(clause)
    valid = valid and start >= 0 and registered_text.count(clause) == 1
    end = start + len(clause)
    clause_segments = []
    for first, last, span in positions:
        left, right = max(first, start), min(last, end)
        if left < right:
            segment = registered_text[left:right]
            clause_segments.append({"paragraph_index": span["paragraph_index"],
                "start": span["start"] + left - first, "end": span["start"] + right - first,
                "slice_sha256": hashlib.sha256(segment.encode()).hexdigest(), "excerpt": segment})
    clause_hash = hashlib.sha256(clause.encode()).hexdigest()
    valid = valid and " ".join(seg["excerpt"] for seg in clause_segments) == clause
    if "clause_text_sha256" in expected:
        valid = valid and expected["clause_text_sha256"] == clause_hash
    if "paragraph_index" in expected:
        valid = valid and len(clause_segments) == 1 and all(
            expected[key] == clause_segments[0][key] for key in ("paragraph_index", "start", "end"))
    if "slices" in expected:
        valid = valid and len(expected["slices"]) == len(clause_segments) and all(
            all(left[key] == right[key] for key in ("paragraph_index", "start", "end", "slice_sha256"))
            for left, right in zip(expected["slices"], clause_segments))
    return {"status": "exact registered source witness verified" if valid else "source witness mismatch",
            "url": source["url"], "cache": source["cache_path"], "raw_sha256": digest,
            "clause_sha256": clause_hash, "registered_version_id": version_id,
            "registered_version_text_sha256": witness["text_sha256"], "registered_clause_segments": clause_segments,
            "excerpt": clause}


def witness(row, source_field, text_field):
    witness = row.get(source_field)
    if not witness:
        return {"status": "unavailable"}
    if row.get("version_track") == "registered_amendment_witness":
        return registered_witness(row, source_field, text_field, witness)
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
        assert record["unresolved_reason"]
    if record["corrected"]:
        record.setdefault("repair_id", f"W2-c{row['canon']}-{row['clause']}")
        record.setdefault("repair_kind", "combined" if record.get("post_repair_mapping") or record.get("source_correction_id") else "substantive_model")
    record.update(canon=row["canon"], clause=row["clause"], book=row["book"], worker=2,
                  version_track=row["version_track"], latin=latin, english=english,
                  translation_status=row.get("english_language_status"), mapping=row["lean_declarations"],
                  module=row["lean_module"], timestamp=datetime.now(timezone.utc).isoformat(),
                  law_in_force_certified=False)
    if latin["status"] not in {"exact pinned source witness verified", "exact registered source witness verified"}:
        assert record.get("registered_source_evidence") or record["final_severity"] == "UNRESOLVED"
    journal = HERE / "assessments.jsonl"
    with journal.open("a", encoding="utf-8") as f:
        f.write(json.dumps(record, ensure_ascii=False) + "\n")
        f.flush()
    assessments.append(record)
    checkpoint = load(HERE / "checkpoint.json") if (HERE / "checkpoint.json").exists() else load(MIRROR / "checkpoint.json")
    done = len(assessments)
    checkpoint.update(completed=done, next_id=ROWS[done]["stable_id"] if done < len(ROWS) else None,
                      updated_at=record["timestamp"], assigned=len(ROWS))
    save(HERE / "checkpoint.json", checkpoint)
    initial = Counter(r["initial_severity"] for r in assessments)
    final = Counter(r["final_severity"] for r in assessments)
    (HERE / "progress.md").write_text(
        f"# Worker 2\n\n{done}/{len(ROWS)} individually assessed.\n\n"
        f"Initial grades: {dict(initial)}.\n\nFinal grades: {dict(final)}.\n\n"
        f"Corrections: {sum(r['corrected'] for r in assessments)}.\n\n"
        f"Unresolved: {final['UNRESOLVED']}.\n\nNext: {checkpoint['next_id']}.\n", encoding="utf-8")
    for name in ("assessments.jsonl", "checkpoint.json", "progress.md"):
        p = HERE / name
        if p.exists():
            tmp = MIRROR / (name + ".tmp")
            shutil.copyfile(p, tmp)
            tmp.replace(MIRROR / name)
    print(f"Recorded {done}/{len(ROWS)}: {record['stable_id']}; next {checkpoint['next_id']}")

if __name__ == "__main__":
    main()
