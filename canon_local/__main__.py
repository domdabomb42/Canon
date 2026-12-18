"""PowerShell-friendly entry point for local Qwen staging."""
import argparse
import json
import statistics
import time
from pathlib import Path
from .client import OllamaClient
from .pipeline import BASE, ROOT, book_of, load_work, process, run, status, select_pending, key


def main():
    parser=argparse.ArgumentParser(prog="python -m canon_local")
    parser.add_argument("--url",default="http://127.0.0.1:11434")
    parser.add_argument("--model",default="qwen3.5:4b")
    parser.add_argument("--timeout",type=int,default=180)
    parser.add_argument("--retries",type=int,default=2)
    parser.add_argument("--context",type=int,default=2048)
    parser.add_argument("--predict",type=int,default=768)
    parser.add_argument("--temperature",type=float,default=0)
    sub=parser.add_subparsers(dest="command",required=True)
    bench=sub.add_parser("benchmark");bench.add_argument("--limit",type=int,default=30)
    task=sub.add_parser("run");task.add_argument("--book",type=int);task.add_argument("--books",type=int,nargs="+")
    task.add_argument("--limit",type=int);task.add_argument("--resume",action="store_true")
    task.add_argument("--force",action="store_true")
    sub.add_parser("status");sub.add_parser("resume");sub.add_parser("triage")
    formalize=sub.add_parser("formalize");formalize.add_argument("--canon",type=int,required=True)
    formalize.add_argument("--clause",required=True);formalize.add_argument("--force",action="store_true")
    ast=sub.add_parser("ast-pilot");ast.add_argument("--canon",type=int,required=True)
    ast.add_argument("--clause",required=True)
    agent=sub.add_parser("agent");agent.add_argument("--canon",type=int,required=True)
    agent.add_argument("--clause",required=True);agent.add_argument("--rounds",type=int,default=5)
    agent.add_argument("--force",action="store_true")
    agent_batch=sub.add_parser("agent-batch");agent_batch.add_argument("--book",type=int,required=True)
    agent_batch.add_argument("--limit",type=int,required=True);agent_batch.add_argument("--rounds",type=int,default=5)
    promotion=sub.add_parser("promote");promotion.add_argument("--key",required=True)
    promotion.add_argument("--review-file",required=True)
    args=parser.parse_args()
    if args.command=="status":
        print(json.dumps(status(),indent=2));return
    if args.command=="triage":
        from .triage import build_queue
        print(json.dumps(build_queue(),indent=2));return
    if args.command=="promote":
        from .promotion import promote
        print(json.dumps(promote(args.key,args.review_file),indent=2));return
    client=OllamaClient(args.url,args.model,args.timeout,args.retries,args.context,args.predict,args.temperature)
    if args.command=="agent-batch":
        from .agentic import run_batch
        from .triage import build_queue
        result=run_batch(args.book,args.limit,client,args.rounds)
        result["codex_queue"]=build_queue()
        print(json.dumps(result,indent=2))
        if result["failed"] or result["compiled"]==0:
            raise SystemExit("Agent batch produced no accepted clause-specific Lean candidates")
        return
    if args.command=="agent":
        from .agentic import run_agent
        from .triage import build_queue
        matches=[(n,c) for n,c in load_work({book_of(args.canon)})
                 if n==args.canon and c["id"]==args.clause]
        if len(matches)!=1:parser.error("Canon clause not found or already covered in Stage 4")
        client.check()
        result=run_agent(matches[0][0],matches[0][1],client,args.rounds,args.force)
        build_queue()
        print(json.dumps({"key":result["key"],"success":result["success"],
                          "classification":result["classification"],"rounds":len(result["rounds"]),
                          "elapsed_seconds":result["elapsed_seconds"],
                          "lean_file":result.get("lean_file"),
                          "last_feedback":result["rounds"][-1].get("compiler_output") or
                                           result["rounds"][-1].get("error") or
                                           result["rounds"][-1].get("blockers")},indent=2))
        if not result["success"]:raise SystemExit(1)
        return
    if args.command=="ast-pilot":
        from . import constrained
        from .pipeline import source_record, verify_lean
        matches=[(n,c) for n,c in load_work({book_of(args.canon)})
                 if n==args.canon and c["id"]==args.clause]
        if len(matches)!=1:parser.error("Canon clause not found or already covered in Stage 4")
        number,clause=matches[0]
        folder=BASE/"checkpoints"/key(number,clause)
        ir_path=folder/"ir.json"
        if not ir_path.exists():parser.error("Run extraction for this clause first")
        source=source_record(number,clause)
        ir=json.loads(ir_path.read_text(encoding="utf-8"))
        client.check()
        model,metrics=client.generate_json(constrained.prompt(source,ir),constrained.SCHEMA,
                                           folder/"raw-ast.json",predict=max(client.predict,1536))
        model=constrained.normalize_identifiers(model)
        constrained.validate(model,source)
        (folder/"ast.json").write_text(json.dumps(model,ensure_ascii=False,indent=2),encoding="utf-8")
        outcome={"supported":model["supported"],"blockers":model["blockers"],"inference":metrics}
        if model["supported"]:
            path=folder/(key(number,clause)+"-ast.lean")
            path.write_text(constrained.generate(source,model),encoding="utf-8")
            compiled,audited,output=verify_lean(path)
            outcome.update({"lean_compiled":compiled,"proof_audit_passed":audited,"compiler_output":output})
        print(json.dumps(outcome,indent=2))
        if not (outcome.get("lean_compiled") and outcome.get("proof_audit_passed")):
            raise SystemExit(1)
        return
    if args.command=="formalize":
        matches=[(n,c) for n,c in load_work({book_of(args.canon)})
                 if n==args.canon and c["id"]==args.clause]
        if len(matches)!=1:parser.error("Canon clause not found or already covered in Stage 4")
        client.check()
        outcome=process(matches[0][0],matches[0][1],client,force=args.force)
        print(json.dumps(outcome,indent=2))
        if not (outcome["lean_compiled"] and outcome["proof_audit_passed"]):
            raise SystemExit(1)
        return
    if args.command=="resume":
        config=BASE/"last_run.json"
        if not config.exists():parser.error("No prior run configuration")
        saved=json.loads(config.read_text(encoding="utf-8"))
        if saved["limit"] is None:
            benchmark=BASE/"benchmark.json"
            if not benchmark.exists() or not json.loads(benchmark.read_text(encoding="utf-8")).get("formalization_ready"):
                parser.error("Unbounded resume is blocked: staged Lean generation is not yet substantive formalization")
        outcomes=run(saved["books"],saved["limit"],client,resume=True,
                     selected_keys=saved.get("selected_keys"))
        if any(r.get("classification")=="pending" for r in outcomes):
            raise SystemExit("Some clauses failed candidate generation; inspect checkpoints and resume")
        return
    if args.command=="run":
        books=args.books or ([args.book] if args.book else None)
        if not books or any(b not in range(1,8) for b in books): parser.error("Choose --book 1..7 or --books 1..7")
        if args.limit is None:
            benchmark=BASE/"benchmark.json"
            if not benchmark.exists() or not json.loads(benchmark.read_text(encoding="utf-8")).get("formalization_ready"):
                parser.error("Unbounded run is blocked: staged Lean generation is not yet substantive formalization")
        BASE.mkdir(parents=True,exist_ok=True)
        selected_keys=([key(n,c) for n,c in (load_work(books)[:args.limit] if args.force else select_pending(books,args.limit))]
                       if args.limit is not None else None)
        (BASE/"last_run.json").write_text(json.dumps({"books":books,"limit":args.limit,
                                                       "selected_keys":selected_keys}),encoding="utf-8")
        outcomes=run(books,args.limit,client,resume=args.resume,force=args.force,
                     selected_keys=selected_keys)
        if any(r.get("classification")=="pending" for r in outcomes):
            raise SystemExit("Some clauses failed candidate generation; inspect checkpoints and resume")
        return
    if args.limit<1:parser.error("--limit must be positive")
    client.check()
    # Representative provisions; classification is provisional until reviewed.
    requested=[204,208,223,228,1732,1311]
    pool=load_work(set(range(2,8)))
    chosen=[]
    for number in requested:
        match=next(((n,c) for n,c in pool if n==number),None)
        if match:chosen.append(match)
    seen={(n,c["id"]) for n,c in chosen}
    chosen += [(n,c) for n,c in pool if (n,c["id"]) not in seen][:max(0,args.limit-len(chosen))]
    chosen=chosen[:args.limit]
    rows=[]
    benchmark_started=time.monotonic()
    print(f"Benchmark: {len(chosen)} clauses selected; completed checkpoints will be reused.",flush=True)
    for index,(number,clause) in enumerate(chosen,1):
        label=f"canon{number}-{clause['id']}"
        print(f"Benchmark {index}/{len(chosen)}: {label}",flush=True)
        result=process(number,clause,client)
        rows.append(result)
        elapsed=time.monotonic()-benchmark_started
        eta=(elapsed/index)*(len(chosen)-index)
        print(f"Completed {index}/{len(chosen)}: {label} "
              f"JSON={result['json_validated']} Lean={result['lean_compiled']} "
              f"ETA={eta:.0f}s",flush=True)
    timings=[sum(r.get(phase,{}).get("elapsed_seconds",0) for phase in
                 ("ast_inference","candidate_inference","candidate_correction_inference","repair_inference"))
             for r in rows]
    tokens=[sum(r.get(phase,{}).get("generated_tokens") or 0 for phase in
                ("ast_inference","candidate_inference","candidate_correction_inference","repair_inference"))
            for r in rows]
    by_book={str(b):len(load_work({b})) for b in range(2,8)}
    avg=statistics.mean(timings) if any(timings) else None
    average_total=statistics.mean([r["total_elapsed_seconds"] for r in rows]) if rows else None
    representations=[json.loads((BASE/"checkpoints"/r["key"]/"ir.json").read_text(encoding="utf-8"))
                     for r in rows if (BASE/"checkpoints"/r["key"]/"ir.json").exists()]
    result={"sample_size":len(rows),"sample_canons":[r["canon"] for r in rows],
            "model":args.model,"average_inference_seconds":avg,
            "average_total_seconds_per_clause":average_total,
            "effective_generated_tokens_per_second":sum(tokens)/sum(timings) if any(timings) else None,
            "json_validity_rate":sum(r["json_validated"] for r in rows)/len(rows) if rows else None,
            "initial_lean_compilation_rate":sum(r.get("initial_lean_compiled",False) for r in rows)/len(rows) if rows else None,
            "compilation_after_repair_rate":sum(r["lean_compiled"] for r in rows)/len(rows) if rows else None,
            "repair_attempts":sum(r.get("repair_attempted",False) for r in rows),
            "candidate_supported_count":sum(r.get("classification")=="candidate" and r.get("lean_compiled") and r.get("proof_audit_passed") for r in rows),
            "candidate_unsupported_count":sum(r.get("classification")=="unsupported" for r in rows),
            "unsupported_template_count":sum(ir["template"]=="unsupported" for ir in representations),
            "ambiguity_count":sum(bool(ir["ambiguities"]) for ir in representations),
            "formalization_ready":False,
            "source_alignment":{"exact_quote":sum(r.get("alignment",{}).get("exact_latin_quote",False) for r in rows),
                                "semantic_review_required":len(rows)},
            "average_retry_overhead":statistics.mean([sum(max(0,r.get(phase,{}).get("attempts",1)-1) for phase in
                ("ast_inference","candidate_inference","candidate_correction_inference","repair_inference")) for r in rows]) if rows else None,
            "remaining_clauses_by_book":by_book,
            "projected_inference_seconds_by_book":{b:round(count*avg,1) for b,count in by_book.items()} if avg else None,
            "projected_inference_seconds_overall":round(sum(by_book.values())*avg,1) if avg else None,
            "projected_total_seconds_by_book":{b:round(count*average_total,1) for b,count in by_book.items()} if average_total else None,
            "projected_total_seconds_overall":round(sum(by_book.values())*average_total,1) if average_total else None,
            "smoke_passed":bool(rows and rows[0]["json_validated"] and rows[0]["lean_compiled"]),
            "benchmark_passed":bool(len(rows)>=6 and all(r["json_validated"] and r["lean_compiled"] and r["proof_audit_passed"] for r in rows))}
    BASE.mkdir(parents=True,exist_ok=True)
    (BASE/"benchmark.json").write_text(json.dumps(result,indent=2),encoding="utf-8")
    (BASE/"benchmark.md").write_text("# Local Qwen benchmark\n\n"+"\n".join(f"- {k}: {v}" for k,v in result.items())+"\n",encoding="utf-8")
    print(json.dumps(result,indent=2))
    if not result["benchmark_passed"]:
        raise SystemExit("Representative benchmark has not passed; unattended run remains blocked")


if __name__=="__main__":main()
