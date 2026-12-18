"""Explicit, hash-bound human review gate for staged code."""
import hashlib
import json
import re
import subprocess
from pathlib import Path
from .pipeline import BASE, ROOT


def promote(key, review_file):
    if not re.fullmatch(r"canon\d+-[A-Za-z0-9_-]+",key):
        raise ValueError("Invalid checkpoint key")
    folder=BASE/"checkpoints"/key
    status=json.loads((folder/"status.json").read_text(encoding="utf-8"))
    ir=(folder/"ir.json")
    suffix="-ast.lean" if status.get("candidate_method")=="constrained_ast" else "-candidate.lean"
    staged=folder/(key+suffix)
    review=json.loads(Path(review_file).read_text(encoding="utf-8"))
    code_hash=hashlib.sha256(staged.read_bytes()).hexdigest()
    ir_hash=hashlib.sha256(ir.read_bytes()).hexdigest()
    if not (status.get("generation_version")==2 and status.get("candidate_validated") and
            status["lean_compiled"] and status["proof_audit_passed"]):
        raise ValueError("Staged code has not passed compilation and audit")
    if not (review.get("semantic_review_approved") is True and review.get("reviewer") and
            review.get("witness_sha256")==status["witness_sha256"] and
            review.get("lean_sha256")==code_hash and review.get("ir_sha256")==ir_hash):
        raise ValueError("Review must approve semantics and bind exact witness, IR, and Lean hashes")
    target=ROOT/"CanonLaw/Stage4/LocalQwen"/(key.replace("-","_")+".lean")
    if target.exists():raise FileExistsError(f"Production file already exists: {target}")
    target.parent.mkdir(parents=True,exist_ok=True)
    root_module=ROOT/"CanonLaw.lean"
    original_root=root_module.read_bytes()
    import_line="import CanonLaw.Stage4.LocalQwen."+target.stem
    if import_line.encode("utf-8") in original_root:
        raise ValueError("Production import already exists")
    target.write_bytes(staged.read_bytes())
    root_module.write_bytes((import_line+"\n").encode("utf-8")+original_root)
    try:
        subprocess.run(["lake","build"],cwd=ROOT,check=True)
        subprocess.run(["python","tools/audit.py"],cwd=ROOT,check=True)
    except Exception:
        target.unlink()
        root_module.write_bytes(original_root)
        raise
    record={"key":key,"reviewer":review["reviewer"],"witness_sha256":status["witness_sha256"],
            "ir_sha256":ir_hash,"lean_sha256":code_hash,"target":str(target.relative_to(ROOT)),
            "semantic_review_approved":True,"legislative_applicability_certified":False}
    (folder/"promotion.json").write_text(json.dumps(record,indent=2),encoding="utf-8")
    status["semantic_review_approved"]=True
    (folder/"status.json").write_text(json.dumps(status,indent=2),encoding="utf-8")
    return record
