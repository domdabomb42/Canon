"""Make a resumable record and append the manually written test for the next item."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import sys

WORKTREE = Path(__file__).resolve().parents[4]
MAIN = WORKTREE.parent / "Canon"
REL = Path("review/audit/comprehensive-semantic/worker-3")
LOCAL = WORKTREE / REL
MIRROR = MAIN / REL

def prepare():
    manual = json.load(sys.stdin)
    manifest = MAIN / REL.parent / "assignments-v2.json"
    if hashlib.sha256(manifest.read_bytes()).hexdigest() != "ed9f324238bef117a4c2e49fc2c0aade1ea435747fe3c313aead990942835a33":
        raise ValueError("Assignment manifest differs from the authorized generation")
    assignment = json.loads(manifest.read_text(encoding="utf-8"))
    ordered_ids = next(w["provision_ids"] for w in assignment["workers"] if w["worker"] == 3)
    inventory = json.loads((MAIN / REL.parent / "inventory.json").read_text(encoding="utf-8"))
    by_id = {r["stable_id"]: r for r in inventory["provisions"]}
    rows = [by_id[identity] for identity in ordered_ids]
    checkpoint = json.loads((LOCAL / "checkpoint.json").read_text(encoding="utf-8"))
    row = rows[checkpoint["completed"]]
    if manual["stable_id"] != row["stable_id"]:
        raise ValueError("Next provision must match assignment")
    if (LOCAL / "pending.json").exists():
        raise ValueError("Complete existing pending assessment first")
    src = row["source_witness"]
    if row["book"] == 6:
        if row["version_track"] == "pinned_1983_archive_witness":
            source_path = WORKTREE / "data/editions/book6_1983_aas.pdf"
        else:
            source_path = WORKTREE / "data/raw/instruments/pascite_2021_la.pdf"
        assert hashlib.sha256(source_path.read_bytes()).hexdigest() == src["source_sha256"]
    test = manual.pop("test")
    batch = checkpoint["completed"] // 50 + 1
    path = LOCAL / f"Batch{batch:03}.lean"
    prior = path.read_text(encoding="utf-8-sig") if path.exists() else "import CanonLaw.Stage4.PenalLaw\n\nnamespace ComprehensiveSemantic.Worker3\nopen CanonLaw.Stage4.PenalLaw\n\nend ComprehensiveSemantic.Worker3\n"
    if not prior.rstrip().endswith("end ComprehensiveSemantic.Worker3"):
        raise ValueError("Test suite missing namespace footer")
    prior = prior.rstrip().removesuffix("end ComprehensiveSemantic.Worker3")
    path.write_text(prior.rstrip() + "\n\n" + test.strip() + "\n\nend ComprehensiveSemantic.Worker3\n", encoding="utf-8")
    d = {**{k:row[k] for k in ("stable_id","canon","clause","source_witness","latin_text","english_text","lean_module","lean_declarations")}, **manual, "test_file": str(path.relative_to(WORKTREE).as_posix()), "compile_status":"pending"}
    pending = LOCAL / "pending.json"
    pending.write_text(json.dumps(d, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
    if os.environ.get("WORKER3_LOCAL_ONLY") != "1":
        shutil.copyfile(pending, MIRROR / "pending.json")

if __name__ == "__main__":
    prepare()
