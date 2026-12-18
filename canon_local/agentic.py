"""Bounded Qwen↔Lean repair loop for source-scoped candidate modules."""
from __future__ import annotations
import hashlib
import json
import time
from pathlib import Path
from .client import ResponseError, InfrastructureError
from .candidate import CODE_SCHEMA, validate_candidate, safe_for_lean
from .pipeline import BASE, SCHEMA, key, source_record, load_work, validate, align, prompt, verify_lean, event

HARNESS_VERSION=1


class SourceEvidenceError(InfrastructureError):
    pass


def agent_prompt(source, ir, prior_code="", feedback="", round_number=1):
    name=f"Canon{source['canon']}_{source['clause']}_"
    task={"canon":source["canon"],"clause":source["clause"],
          "latin_text":source["latin_text"],"english_text_unreviewed":source["english_text"],
          "source_version_id":source["source_version_id"],"extraction":ir}
    instructions=(
        "You are drafting a witness-scoped Lean 4 candidate and can request a real Lean compile "
        "by submitting JSON. The harness will return validation, compiler, and dependency-audit "
        "feedback on the next round. Do not pretend compilation succeeded. "
        "Return only JSON matching the schema. supported=true means submit complete lean_code "
        "and map EVERY declaration to an exact contiguous Latin source_quote. "
        "Begin with import Std, then set_option autoImplicit false, then "
        "namespace CanonLaw.LocalQwen; close that namespace at the end. "
        f"Every declaration name begins {name}. "
        "Define the clause-specific legal proposition using named domain predicates and the exact "
        "direction of the source. A definition of a source-scoped Prop does not assert the canon "
        "as a theorem or prove it from theology. Facts and rule applicability must be explicit. "
        "Theorems are optional; prove only what follows from explicit definitions and hypotheses. "
        "Never write sorry, admit, axiom, constant, opaque, unsafe, partial, #eval, IO, "
        "generic (premise consequence : Prop), or := True. "
        "Do not turn necessary conditions into sufficient conditions or infer permission from silence. "
        "If the precise clause cannot be represented, supported=false with explicit blockers and no Lean code. "
        "This is a candidate for qualified canonical review, not a law-in-force judgment. "
        f"Round {round_number}.\n")
    if feedback:
        instructions += "Previous feedback: "+feedback[-2200:]+"\n"
    if prior_code:
        instructions += "Previous Lean draft to revise:\n"+prior_code[-4500:]+"\n"
    return instructions+"Source and extraction:\n"+json.dumps(task,ensure_ascii=False)


def load_ir(folder, source, client):
    ir_path=folder/"ir.json"
    if ir_path.exists():
        try:
            ir=validate(json.loads(ir_path.read_text(encoding="utf-8")))
            align(ir,source)
        except (ValueError,KeyError,TypeError) as exc:
            raise SourceEvidenceError(f"Cached extraction lacks exact source evidence: {exc}") from exc
        return ir,None
    ir,metrics=client.generate_json(prompt(source),SCHEMA,
                                    folder/"agent-extraction.json")
    try:
        validate(ir);align(ir,source)
    except (ValueError,KeyError,TypeError) as exc:
        raise SourceEvidenceError(f"New extraction lacks exact source evidence: {exc}") from exc
    ir_path.write_text(json.dumps(ir,ensure_ascii=False,indent=2),encoding="utf-8")
    return ir,metrics


def run_agent(number, clause, client, max_rounds=5, force=False):
    if not 1<=max_rounds<=12:raise ValueError("max_rounds must be 1..12")
    source=source_record(number,clause)
    name=key(number,clause)
    folder=BASE/"checkpoints"/name
    folder.mkdir(parents=True,exist_ok=True)
    fingerprint=hashlib.sha256(json.dumps(source,sort_keys=True,ensure_ascii=False).encode("utf-8")).hexdigest()
    status_path=folder/"agent-status.json"
    if status_path.exists() and not force:
        previous=json.loads(status_path.read_text(encoding="utf-8"))
        if (previous.get("harness_version")==HARNESS_VERSION and
            previous.get("source_fingerprint")==fingerprint and previous.get("model")==client.model and
            previous.get("success")):
            return previous
    if (folder/"promotion.json").exists() and force:
        raise ValueError("Promoted checkpoint cannot be overwritten")
    ir,extraction_metrics=load_ir(folder,source,client)
    result={"key":name,"harness_version":HARNESS_VERSION,"model":client.model,
            "source_fingerprint":fingerprint,"witness_sha256":source["witness_sha256"],
            "max_rounds":max_rounds,"success":False,"classification":"pending",
            "semantic_review_required":True,"semantic_review_approved":False,
            "legislative_applicability_certified":False,"rounds":[],
            "extraction_inference":extraction_metrics}
    ast_seed=folder/f"{name}-ast.lean"
    prior_code=ast_seed.read_text(encoding="utf-8") if ast_seed.exists() else ""
    feedback=("A prior Qwen-produced constrained AST candidate is provided. "
              "Check its scope and direction; submit a complete reviewed Lean draft or state a blocker."
              if prior_code else "")
    if not prior_code:
        old_raw=folder/"raw-candidate-attempt1.json"
        if old_raw.exists():
            try:
                prior=json.loads(json.loads(old_raw.read_text(encoding="utf-8"))["response"])
                prior_code=prior.get("lean_code","") if isinstance(prior,dict) else ""
                if prior_code:
                    feedback="The prior Qwen Lean draft failed validation or compilation. Repair it; do not preserve placeholders."
            except (ValueError,KeyError,TypeError):
                pass
    started=time.monotonic()
    for round_number in range(1,max_rounds+1):
        entry={"round":round_number}
        try:
            candidate,metrics=client.generate_json(
                agent_prompt(source,ir,prior_code,feedback,round_number),CODE_SCHEMA,
                folder/f"agent-round{round_number}.json",predict=max(client.predict,2048),
                context=max(client.context,4096))
            entry["inference"]=metrics
            (folder/f"agent-candidate{round_number}.json").write_text(
                json.dumps(candidate,ensure_ascii=False,indent=2),encoding="utf-8")
            if not candidate.get("supported"):
                validate_candidate(candidate,source)
                entry["blockers"]=candidate["blockers"]
                feedback="An unsupported classification was recorded. Try one explicit source-scoped proposition with named predicates if possible."
                result["rounds"].append(entry)
                if round_number>=2:
                    result["classification"]="unsupported"
                    break
                continue
            prior_code=candidate.get("lean_code","")
            validate_candidate(candidate,source)
            safe_for_lean(prior_code)
            staged=folder/f"{name}-agent-round{round_number}.lean"
            staged.write_text(prior_code,encoding="utf-8")
            compiled,audited,compiler_output=verify_lean(staged)
            entry.update({"lean_compiled":compiled,"proof_audit_passed":audited,
                          "compiler_output":compiler_output[-3000:]})
            if compiled and audited:
                accepted=folder/f"{name}-agent.lean"
                accepted.write_text(prior_code,encoding="utf-8")
                (folder/"agent-candidate.json").write_text(
                    json.dumps(candidate,ensure_ascii=False,indent=2),encoding="utf-8")
                result.update({"success":True,"classification":"candidate",
                               "lean_file":str(accepted),"candidate_validated":True,
                               "lean_compiled":True,"proof_audit_passed":True})
                result["rounds"].append(entry)
                break
            feedback="Lean compiler or dependency audit failed:\n"+compiler_output[-2200:]
        except (ValueError,KeyError,TypeError,ResponseError) as exc:
            entry["error"]=str(exc)
            feedback="Validation failed: "+str(exc)
        result["rounds"].append(entry)
    result["elapsed_seconds"]=round(time.monotonic()-started,3)
    status_path.write_text(json.dumps(result,ensure_ascii=False,indent=2),encoding="utf-8")
    event({"key":name,"agentic_success":result["success"],"agentic_classification":result["classification"],
           "rounds":len(result["rounds"])})
    return result


def run_batch(book, limit, client, max_rounds=5):
    if book not in range(1,8) or limit<1:
        raise ValueError("Choose one book and a positive bounded limit")
    client.check()
    pending=[]
    for number,clause in load_work({book}):
        source=source_record(number,clause)
        folder=BASE/"checkpoints"/key(number,clause)
        path=folder/"agent-status.json"
        if path.exists():
            old=json.loads(path.read_text(encoding="utf-8"))
            fingerprint=hashlib.sha256(json.dumps(source,sort_keys=True,ensure_ascii=False).encode("utf-8")).hexdigest()
            if (old.get("harness_version")==HARNESS_VERSION and old.get("source_fingerprint")==fingerprint
                and old.get("model")==client.model and old.get("classification") in {"candidate","unsupported"}):
                continue
        pending.append((number,clause))
        if len(pending)>=limit:break
    results=[];started=time.monotonic();infrastructure_failures=0
    def record_failure(number, clause, classification, exc):
        source=source_record(number,clause)
        name=key(number,clause)
        folder=BASE/"checkpoints"/name
        folder.mkdir(parents=True,exist_ok=True)
        fingerprint=hashlib.sha256(json.dumps(source,sort_keys=True,ensure_ascii=False).encode("utf-8")).hexdigest()
        failed={"key":name,"harness_version":HARNESS_VERSION,"model":client.model,
                "source_fingerprint":fingerprint,"witness_sha256":source["witness_sha256"],
                "success":False,"classification":classification,
                "semantic_review_required":True,"semantic_review_approved":False,
                "legislative_applicability_certified":False,
                "rounds":[{"round":0,"error":str(exc)}]}
        (folder/"agent-status.json").write_text(json.dumps(failed,ensure_ascii=False,indent=2),encoding="utf-8")
        return failed
    try:
        for number,clause in pending:
            try:
                result=run_agent(number,clause,client,max_rounds)
                infrastructure_failures=0
            except (ValueError,ResponseError) as exc:
                result=record_failure(number,clause,"failed",exc)
            except SourceEvidenceError as exc:
                record_failure(number,clause,"source_evidence_error",exc)
                raise
            except InfrastructureError as exc:
                infrastructure_failures+=1
                event({"key":key(number,clause),"agentic_infrastructure_error":str(exc)})
                if infrastructure_failures>=3:raise
                result=record_failure(number,clause,"infrastructure_error",exc)
            results.append(result)
            elapsed=time.monotonic()-started
            eta=(elapsed/len(results))*(len(pending)-len(results))
            print(f"{len(results)}/{len(pending)} {result['key']} {result['classification']} "
                  f"elapsed={elapsed:.1f}s ETA={eta:.1f}s",flush=True)
    except KeyboardInterrupt:
        print("Agent batch interrupted; per-clause checkpoints remain available.",flush=True)
    summary={"requested":len(pending),"attempted":len(results),
             "compiled":sum(r.get("success",False) for r in results),
             "unsupported":sum(r.get("classification")=="unsupported" for r in results),
             "failed":sum(r.get("classification") in {"pending","failed","infrastructure_error","source_evidence_error"} for r in results),
             "elapsed_seconds":round(time.monotonic()-started,3)}
    BASE.mkdir(parents=True,exist_ok=True)
    (BASE/"agent-batch-summary.json").write_text(json.dumps(summary,indent=2),encoding="utf-8")
    return summary
