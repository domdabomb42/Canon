"""Resumable local clause extraction and isolated Lean staging."""
from __future__ import annotations
import hashlib
import json
import re
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path
from .client import OllamaClient, InfrastructureError, ResponseError
from .candidate import CODE_SCHEMA, candidate_prompt, validate_candidate, DECL
from . import constrained

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / "review/local_qwen"
INVENTORY = ROOT / "data/processed/reconciled-candidate-inventory.json"
COVERAGE = ROOT / "review/stage4/coverage.json"
BOOKS = [(1,203),(204,746),(747,833),(834,1253),(1254,1310),(1311,1399),(1400,1752)]


class CandidateClassified(Exception):
    """Valid explicit unsupported classification; not a compiler failure."""


class CandidateCompleted(Exception):
    """A constrained, clause-specific candidate passed Lean and dependency audit."""
SCHEMA = {"type":"object", "additionalProperties":False,
          "required":["kind","source_quote","premises","consequences","exceptions","authority_requirements","dependencies","cross_references","ambiguities","template"],
          "properties":{
              "kind":{"type":"string","enum":["conditional","exception","cross_reference","office","right","obligation","procedure","penal","other"]},
              "source_quote":{"type":"string"},
              **{key:{"type":"array","items":{"type":"string"}} for key in
                 ("premises","consequences","exceptions","authority_requirements","dependencies","cross_references","ambiguities")},
              "template":{"type":"string","enum":["conditional","necessary_condition","obligation","permission","classification","unsupported"]}}}


def validate(ir):
    if not isinstance(ir, dict) or set(ir) != set(SCHEMA["required"]):
        raise ValueError("Intermediate representation has missing or extra fields")
    for key, spec in SCHEMA["properties"].items():
        value = ir[key]
        if spec["type"] == "array" and (not isinstance(value,list) or not all(isinstance(x,str) for x in value)):
            raise ValueError(f"Invalid {key}")
        if spec["type"] == "string" and (not isinstance(value,str) or ("enum" in spec and value not in spec["enum"])):
            raise ValueError(f"Invalid {key}")
    return ir


def book_of(canon):
    return next(i for i,(lo,hi) in enumerate(BOOKS,1) if lo <= canon <= hi)


def load_work(books):
    if not INVENTORY.exists() or not COVERAGE.exists():
        raise InfrastructureError("Local source inventory or Stage 4 coverage is missing; regenerate with repository tools")
    inventory = json.loads(INVENTORY.read_text(encoding="utf-8"))
    coverage = json.loads(COVERAGE.read_text(encoding="utf-8"))
    complete = {(str(p["canon"]),p["clause"]) for p in coverage["provisions"]
                if p.get("mathematical_formalization") == "complete_relative_to_local_witness"}
    items = []
    for canon in inventory["canons"]:
        number = int(canon["id"])
        if book_of(number) not in books: continue
        for clause in canon["clauses"]:
            if (canon["id"],clause["id"]) in complete: continue
            items.append((number,clause))
    return items


def key(number, clause):
    return f"canon{number}-{re.sub('[^A-Za-z0-9_-]','_',clause['id'])}"


def checkpoint_current(number, clause):
    path = BASE/"checkpoints"/key(number,clause)/"status.json"
    if not path.exists(): return False
    source = source_record(number,clause)
    fingerprint = hashlib.sha256(json.dumps(source,sort_keys=True,ensure_ascii=False).encode("utf-8")).hexdigest()
    try:
        old = json.loads(path.read_text(encoding="utf-8"))
    except (ValueError,OSError):
        return False
    return (old.get("source_fingerprint") == fingerprint and
            old.get("generation_version") == 2 and
            (bool(old.get("lean_compiled")) or old.get("classification") == "unsupported"))


def select_pending(books, limit):
    return [(n,c) for n,c in load_work(books) if not checkpoint_current(n,c)][:limit]


def source_record(number, clause):
    latin = clause.get("latin_text")
    if not latin:
        raise InfrastructureError(f"Canon {number} {clause['id']} lacks local Latin witness")
    return {"canon":number,"book":book_of(number),"clause":clause["id"],
            "latin_text":latin,"english_text":clause.get("english_text"),
            "english_language_status":clause.get("english_language_status"),
            "alignment_status":clause.get("alignment_status"),
            "source_version_id":clause.get("source_version_id"),
            "source_version_certified":clause.get("source_version_certified",False),
            "latin_source_span":clause.get("latin_source_span"),
            "english_source_span":clause.get("english_source_span"),
            "inventory":str(INVENTORY.relative_to(ROOT)),
            "witness_sha256":hashlib.sha256(latin.encode("utf-8")).hexdigest()}


def align(ir, source):
    quote = ir["source_quote"].strip()
    if not quote or quote not in source["latin_text"]:
        raise ValueError("Model quote is not an exact span of the Latin witness")
    return {"exact_latin_quote":True,"witness_sha256":source["witness_sha256"],
            "semantic_fidelity":"requires_review"}


def prompt(source):
    return ("Extract a cautious, source-scoped structural representation of this Latin canon clause. "
            "Return only JSON matching the schema. Quote a contiguous exact substring of the Latin text in source_quote. "
            "List premises and consequences separately; a necessary condition is not a sufficient condition. "
            "If uncertain, add an ambiguity and use unsupported. Never invent a missing premise, exception, permission, or translation. "
            "English is unreviewed context only.\n" + json.dumps(source,ensure_ascii=False))


def verify_lean(path):
    from importlib.util import spec_from_file_location, module_from_spec
    spec = spec_from_file_location("proof_audit",ROOT/"tools/audit.py")
    module = module_from_spec(spec); spec.loader.exec_module(module)
    violations = module.inspect_source(path.read_text(encoding="utf-8"))
    if violations: return False,False,str(violations)
    try:
        result = subprocess.run(["lake","env","lean",str(path)],cwd=ROOT,
                                capture_output=True,text=True,encoding="utf-8",errors="replace",timeout=180)
    except (OSError,subprocess.TimeoutExpired) as exc:
        raise InfrastructureError(f"Lean unavailable: {exc}") from exc
    output=(result.stdout+result.stderr)[-5000:]
    if result.returncode: return False,False,output
    names=DECL.findall(path.read_text(encoding="utf-8"))
    probe=path.with_name(path.stem+"-audit.lean")
    probe.write_text(path.read_text(encoding="utf-8")+"\n"+
                     "\n".join("#print axioms CanonLaw.LocalQwen."+name for name in names)+"\n",encoding="utf-8")
    try:
        audit=subprocess.run(["lake","env","lean",str(probe)],cwd=ROOT,
                             capture_output=True,text=True,encoding="utf-8",errors="replace",timeout=180)
    finally:
        probe.unlink(missing_ok=True)
    audit_text=audit.stdout+audit.stderr
    forbidden_axioms=re.findall(r"depends on axioms: \[([^\]]*)\]",audit_text)
    allowed=all(all(name.strip()=="propext" for name in group.split(",")) for group in forbidden_axioms)
    inspected=(audit_text.count("does not depend on any axioms")+len(forbidden_axioms)) >= len(names)
    return True,bool(audit.returncode==0 and allowed and inspected),output+audit_text[-3000:]


def event(record):
    BASE.mkdir(parents=True,exist_ok=True)
    with (BASE/"events.jsonl").open("a",encoding="utf-8") as stream:
        stream.write(json.dumps({"time":datetime.now(timezone.utc).isoformat(),**record},ensure_ascii=False)+"\n")


def process(number, clause, client, force=False):
    started = time.monotonic()
    name = key(number,clause)
    folder = BASE/"checkpoints"/name
    if force and (folder/"promotion.json").exists():
        raise ValueError(f"{name} has a promoted review; refuse to overwrite its checkpoint")
    source = source_record(number,clause)
    source_fingerprint = hashlib.sha256(json.dumps(source,sort_keys=True,ensure_ascii=False).encode("utf-8")).hexdigest()
    checkpoint = folder/"status.json"
    old=json.loads(checkpoint.read_text(encoding="utf-8")) if checkpoint.exists() else {}
    if not force and checkpoint_current(number,clause):
        return old
    folder.mkdir(parents=True,exist_ok=True)
    (folder/"source.json").write_text(json.dumps(source,ensure_ascii=False,indent=2),encoding="utf-8")
    result = {"key":name,"book":source["book"],"canon":number,"clause":clause["id"],
              "generation_version":2,"classification":"pending",
              "witness_sha256":source["witness_sha256"],"extraction_successful":False,
              "source_fingerprint":source_fingerprint,
              "json_validated":False,"lean_generated":False,"lean_compiled":False,
              "proof_audit_passed":False,"semantic_review_required":True,
              "semantic_review_approved":False,"legislative_applicability_certified":False}
    try:
        cached_ir=folder/"ir.json"
        if old.get("source_fingerprint")==source_fingerprint and cached_ir.exists():
            ir=validate(json.loads(cached_ir.read_text(encoding="utf-8")))
            align(ir,source)
            metrics=old.get("extraction_inference") or old.get("inference") or {}
        else:
            ir, metrics = client.generate_json(prompt(source),SCHEMA,folder/"raw.json")
            validate(ir)
            try:
                align(ir,source)
            except ValueError:
                correction_prompt=(prompt(source)+"\nThe previous source_quote was inexact: "+
                                   json.dumps(ir["source_quote"],ensure_ascii=False)+
                                   "\nUse an exact contiguous Latin substring. Return the whole JSON object.")
                ir, repair_metrics=client.generate_json(correction_prompt,SCHEMA,folder/"raw-alignment-repair.json")
                validate(ir);align(ir,source)
                metrics={"elapsed_seconds":metrics.get("elapsed_seconds",0)+repair_metrics.get("elapsed_seconds",0),
                         "attempts":metrics.get("attempts",1)+repair_metrics.get("attempts",1),
                         "prompt_tokens":(metrics.get("prompt_tokens") or 0)+(repair_metrics.get("prompt_tokens") or 0),
                         "generated_tokens":(metrics.get("generated_tokens") or 0)+(repair_metrics.get("generated_tokens") or 0),
                         "alignment_retries":1}
            cached_ir.write_text(json.dumps(ir,ensure_ascii=False,indent=2),encoding="utf-8")
        result["extraction_successful"] = True
        result["json_validated"] = True
        result["extraction_inference"] = metrics
        result["alignment"] = align(ir,source)
        try:
            ast,ast_metrics=client.generate_json(constrained.prompt(source,ir),constrained.SCHEMA,
                                                 folder/"raw-ast.json",predict=max(client.predict,1536))
            result["ast_inference"]=ast_metrics
            ast=constrained.normalize_identifiers(ast)
            constrained.validate(ast,source)
            (folder/"ast.json").write_text(json.dumps(ast,ensure_ascii=False,indent=2),encoding="utf-8")
            if ast["supported"]:
                ast_path=folder/(name+"-ast.lean")
                ast_path.write_text(constrained.generate(source,ast),encoding="utf-8")
                compiled,audited,output=verify_lean(ast_path)
                result.update({"candidate_validated":True,"candidate_method":"constrained_ast",
                               "classification":"candidate","lean_generated":True,
                               "initial_lean_compiled":compiled,"lean_compiled":compiled,
                               "proof_audit_passed":audited,"compiler_output":output})
                if compiled and audited:
                    raise CandidateCompleted()
            else:
                result["ast_blockers"]=ast["blockers"]
        except (ValueError,KeyError,TypeError,ResponseError) as exc:
            result["ast_error"]=str(exc)
        candidate, code_metrics=client.generate_json(candidate_prompt(source,ir),CODE_SCHEMA,
                                                     folder/"raw-candidate.json",predict=max(client.predict,1536))
        result["candidate_inference"] = code_metrics
        try:
            validate_candidate(candidate,source)
        except ValueError as exc:
            correction=(candidate_prompt(source,ir)+"\nYour previous candidate failed validation: "+str(exc)+
                        "\nRemove every forbidden placeholder and unproved theorem. "
                        "If a faithful candidate is impossible, return supported=false with blockers. "
                        "Previous candidate:\n"+json.dumps(candidate,ensure_ascii=False))
            candidate, correction_metrics=client.generate_json(correction,CODE_SCHEMA,
                                        folder/"raw-candidate-correction.json",predict=max(client.predict,1536))
            validate_candidate(candidate,source)
            result["candidate_correction_inference"]=correction_metrics
        (folder/"candidate.json").write_text(json.dumps(candidate,ensure_ascii=False,indent=2),encoding="utf-8")
        if not candidate["supported"]:
            result["classification"]="unsupported"
            result["blockers"]=candidate["blockers"]
            result["candidate_validated"]=True
            result["compiler_output"]="Candidate explicitly classified as unsupported"
            raise CandidateClassified()
        result["candidate_validated"]=True
        result["classification"]="candidate"
        staged = folder/(name+"-candidate.lean")
        staged.write_text(candidate["lean_code"],encoding="utf-8")
        result["lean_generated"] = True
        compiled,audited,output = verify_lean(staged)
        result["initial_lean_compiled"] = compiled
        result["repair_attempted"] = False
        if not compiled:
            result["repair_attempted"] = True
            repair_prompt=(candidate_prompt(source,ir)+"\nRepair only Lean syntax or proof errors in this candidate. "
                           "Preserve the legal meaning and exact declaration source mappings. "
                           "Compiler output:\n"+output+"\nPrevious candidate:\n"+
                           json.dumps(candidate,ensure_ascii=False))
            repaired, repair_metrics=client.generate_json(repair_prompt,CODE_SCHEMA,
                                                          folder/"raw-lean-repair.json",predict=max(client.predict,1536))
            validate_candidate(repaired,source)
            if repaired["supported"] and {d["name"] for d in repaired["declarations"]}=={d["name"] for d in candidate["declarations"]}:
                staged.with_name(staged.stem+"-initial.lean").write_text(staged.read_text(encoding="utf-8"),encoding="utf-8")
                staged.write_text(repaired["lean_code"],encoding="utf-8")
                (folder/"candidate.json").write_text(json.dumps(repaired,ensure_ascii=False,indent=2),encoding="utf-8")
                compiled,audited,repair_output=verify_lean(staged)
                output += "\nRepair result:\n"+repair_output
                result["repair_inference"]=repair_metrics
        result["lean_compiled"],result["proof_audit_passed"] = compiled,audited
        result["compiler_output"] = output
    except (CandidateClassified,CandidateCompleted):
        pass
    except InfrastructureError:
        raise
    except (ValueError,KeyError,TypeError,RuntimeError) as exc:
        result["error"] = str(exc)
    result["total_elapsed_seconds"] = round(time.monotonic()-started,3)
    checkpoint.write_text(json.dumps(result,ensure_ascii=False,indent=2),encoding="utf-8")
    event({"key":name,"compiled":result["lean_compiled"],"error":result.get("error")})
    return result


def run(books, limit, client, resume=False, force=False, selected_keys=None):
    items = load_work(books)
    if not resume and limit is None:
        raise ValueError("Unbounded processing requires --resume")
    client.check()
    if selected_keys is not None:
        selected = set(selected_keys)
        items = [(n,c) for n,c in items if key(n,c) in selected]
    elif limit is not None:
        items = select_pending(books,limit)
    done = []; start=time.monotonic(); infrastructure_failures=0; verification_failures=0
    try:
        for number,clause in items:
            try:
                outcome = process(number,clause,client,force)
                infrastructure_failures=0
            except InfrastructureError as exc:
                infrastructure_failures+=1
                event({"key":key(number,clause),"infrastructure_error":str(exc)})
                if infrastructure_failures >= 3: raise
                print(f"Infrastructure failure {infrastructure_failures}/3: {exc}",flush=True)
                continue
            done.append(outcome)
            verification_failures = 0 if (outcome["lean_compiled"] or outcome.get("classification")=="unsupported") else verification_failures+1
            if verification_failures >= 3:
                raise InfrastructureError("Three consecutive verification failures; inspect checkpoints before resuming")
            elapsed=time.monotonic()-start
            rate=elapsed/len(done)
            eta=rate*(len(items)-len(done))
            print(f"{len(done)}/{len(items)} {outcome['key']} classification={outcome.get('classification')} compiled={outcome['lean_compiled']} elapsed={elapsed:.1f}s ETA={eta:.1f}s",flush=True)
            if len(done)%5==0: summary(done,len(items),elapsed)
    except KeyboardInterrupt:
        print("Interrupted; checkpoints are saved. Run resume to continue.",flush=True)
    finally:
        summary(done,len(items),time.monotonic()-start)
    return done


def summary(done,total,elapsed):
    BASE.mkdir(parents=True,exist_ok=True)
    payload={"attempted_this_run":len(done),"requested":total,"compiled_this_run":sum(x["lean_compiled"] for x in done),
             "unsupported_this_run":sum(x.get("classification")=="unsupported" for x in done),
             "failed_this_run":sum(x.get("classification")=="pending" for x in done),
             "elapsed_seconds":round(elapsed,2),"semantic_approved":0,"legislative_certified":0}
    (BASE/"summary.json").write_text(json.dumps(payload,indent=2),encoding="utf-8")
    (BASE/"summary.md").write_text("# Local Qwen run\n\n"+"\n".join(f"- {k}: {v}" for k,v in payload.items())+"\n",encoding="utf-8")


def status():
    files=list((BASE/"checkpoints").glob("*/status.json"))
    rows=[json.loads(p.read_text(encoding="utf-8")) for p in files]
    agent_files=list((BASE/"checkpoints").glob("*/agent-status.json"))
    agent_rows=[json.loads(p.read_text(encoding="utf-8")) for p in agent_files]
    return {"attempted":len(rows),"compiled":sum(r.get("generation_version")==2 and r.get("lean_compiled",False) for r in rows),
            "failed":sum(r.get("generation_version")==2 and not r.get("lean_compiled",False) and r.get("classification")!="unsupported" for r in rows),
            "clause_specific_compiled":sum(r.get("generation_version")==2 and r.get("lean_compiled",False) and r.get("proof_audit_passed",False) for r in rows),
            "unsupported":sum(r.get("generation_version")==2 and r.get("classification")=="unsupported" for r in rows),
            "legacy_generic":sum(r.get("generation_version")!=2 for r in rows),
            "agentic_attempted":len(agent_rows),
            "agentic_compiled":sum(r.get("success",False) for r in agent_rows),
            "agentic_blocked_or_failed":sum(not r.get("success",False) for r in agent_rows),
            "semantic_review_required":sum(r.get("semantic_review_required",False) and not r.get("semantic_review_approved",False) for r in rows),
            "semantic_review_approved":sum(r.get("semantic_review_approved",False) for r in rows),
            "legislative_applicability_certified":sum(r.get("legislative_applicability_certified",False) for r in rows)}
