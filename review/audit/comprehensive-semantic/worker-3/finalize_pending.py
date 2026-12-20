"""Validate and record one manually assessed provision after its Lean regression passes."""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess

WORKTREE = Path(__file__).resolve().parents[4]
MAIN = WORKTREE.parent / "Canon"
REL = Path("review/audit/comprehensive-semantic/worker-3")
LOCAL = WORKTREE / REL
MIRROR = MAIN / REL

def read(path):
    return json.loads(path.read_text(encoding="utf-8"))

def write(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temporary.replace(path)

def main():
    manifest = MAIN / REL.parent / "assignments-v2.json"
    if hashlib.sha256(manifest.read_bytes()).hexdigest() != "ed9f324238bef117a4c2e49fc2c0aade1ea435747fe3c313aead990942835a33":
        raise ValueError("Assignment manifest differs from the authorized generation")
    assignment = json.loads(manifest.read_text(encoding="utf-8"))
    ordered_ids = next(w["provision_ids"] for w in assignment["workers"] if w["worker"] == 3)
    inventory = json.loads((MAIN / REL.parent / "inventory.json").read_text(encoding="utf-8"))
    by_id = {r["stable_id"]: r for r in inventory["provisions"]}
    rows = [by_id[identity] for identity in ordered_ids]
    assessments = LOCAL / "assessments.jsonl"
    previous = [json.loads(line) for line in assessments.read_text(encoding="utf-8").splitlines() if line] if assessments.exists() else []
    index = len(previous)
    row = rows[index]
    pending = read(LOCAL / "pending.json")
    if pending["stable_id"] != row["stable_id"]:
        raise ValueError("Pending ID must be the next assigned inventory ID")
    if [a["stable_id"] for a in previous] != [r["stable_id"] for r in rows[:index]]:
        raise ValueError("Assessment sequence differs from frozen assignment")
    test_path = pending["test_file"]
    env = dict(os.environ)
    env["LEAN_PATH"] = str(WORKTREE / ".lake/build/lib/lean")
    completed = subprocess.run(["lean", "-j", "1", test_path], cwd=WORKTREE, env=env, check=False, capture_output=True, text=True, encoding="utf-8", errors="replace")
    if completed.returncode:
        print(completed.stdout, completed.stderr)
        raise SystemExit(completed.returncode)
    pending["compile_status"] = "passed"
    pending["compile_command"] = f"LEAN_PATH=worktree cache; lean -j 1 {test_path}"
    pending["completed_utc"] = datetime.now(timezone.utc).isoformat()
    with assessments.open("a", encoding="utf-8") as stream:
        stream.write(json.dumps(pending, ensure_ascii=False) + "\n")
    previous.append(pending)
    checkpoint_path = LOCAL / "checkpoint.json"
    old_checkpoint = read(checkpoint_path) if checkpoint_path.exists() else read(MIRROR / "checkpoint.json")
    checkpoint = dict(worker=3, completed=index+1, assigned=len(rows), next_id=rows[index+1]["stable_id"] if index+1 < len(rows) else None, verified_batches=old_checkpoint["verified_batches"], assignment_generation=assignment["generation"])
    write(checkpoint_path, checkpoint)
    counts = Counter(a["final_severity"] for a in previous)
    corrected = sum(bool(a["corrected"]) for a in previous)
    (LOCAL / "progress.md").write_text("# Worker 3\n\n" + f"{index+1}/{len(rows)} individually assessed. Final grades {dict(counts)}. Corrected {corrected}. Next ID {checkpoint['next_id']}.\n", encoding="utf-8")
    if os.environ.get("WORKER3_LOCAL_ONLY") != "1":
        for artifact in ("assessments.jsonl", "checkpoint.json", "progress.md"):
            shutil.copyfile(LOCAL / artifact, MIRROR / artifact)
        mirror_pending = MIRROR / "pending.json"
        if mirror_pending.exists():
            mirror_pending.unlink()
    (LOCAL / "pending.json").unlink()
    print(f"Recorded {pending['stable_id']}; {index+1}/{len(rows)}.")
if __name__ == "__main__":
    main()
