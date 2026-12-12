"""Derive persistent task readiness, text-free findings, and honest coverage."""
from __future__ import annotations
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

def read(path: str):
    return json.loads((ROOT/path).read_text(encoding='utf-8'))

def write(path: str, value) -> None:
    (ROOT/path).write_text(json.dumps(value, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')

def task_progress(tasks: list[dict]) -> dict:
    by_id = {t['id']: t for t in tasks}
    if len(by_id) != len(tasks): raise ValueError('Duplicate task ID')
    def visit(identifier: str, seen: set[str]):
        if identifier in seen: raise ValueError('Task dependency cycle')
        if identifier not in by_id: raise ValueError('Missing task dependency')
        for dependency in by_id[identifier]['dependencies']:
            visit(dependency, seen | {identifier})
    rows = []
    for task in tasks:
        visit(task['id'], set())
        if task['status'] not in {'pending','in_progress','complete'}:
            raise ValueError('Invalid task status')
        unmet = [d for d in task['dependencies'] if by_id[d]['status'] != 'complete']
        if task['status'] == 'complete' and unmet:
            raise ValueError('Completed task has unfinished dependencies')
        rows.append({'id':task['id'], 'status':task['status'], 'unmet_dependencies':unmet,
                     'ready':task['status'] != 'complete' and not unmet and task.get('work_item_kind') != 'aggregate'})
    ready = [r['id'] for r in rows if r['ready']]
    return {'next_dependency_ready_task': ready[0] if ready else None,
            'ready_tasks': ready, 'tasks': rows,
            'completed_work_items':sum(t['status']=='complete' and t.get('work_item_kind')!='aggregate' for t in tasks)}

def finding_registry(candidates: list[dict], editions: dict, reviews: dict) -> dict:
    rows = []
    for candidate in candidates:
        identity = {k:candidate[k] for k in ('category','canons','detection_rule')}
        identity['source_urls'] = sorted(candidate['source_urls'])
        # Retain independent reference occurrences with the same source/target pair.
        identity['detail'] = candidate['preliminary_explanation'] if candidate['category'].startswith('missing') else None
        key = 'finding:'+hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:16]
        rows.append({'id':key,'category':candidate['category'],'canons':candidate['canons'],
                     'source_urls':identity['source_urls'],'generated_candidate_id':candidate['id'],
                     'status':'review_candidate','evidence_kind':candidate['evidence_kind'],
                     'legal_inconsistency_verified':False})
    targets = {a['target_key'] for a in editions['selected_page_alignments']}
    for target in sorted(targets):
        aligned = {a['page_language']:a for a in editions['selected_page_alignments'] if a['target_key']==target}
        left = {m['version_id'] for m in aligned.get('latin',{}).get('matches',[])}
        right = {m['version_id'] for m in aligned.get('english',{}).get('matches',[])}
        if left and right and left.isdisjoint(right):
            rows.append({'id':'edition:'+target+':page-version-difference','category':'recorded_witness_version_difference',
                         'target_key':target,'latin_versions':sorted(left),'english_versions':sorted(right),
                         'status':'observed_source_difference','evidence_kind':'pinned_witness_comparison',
                         'comparison_statuses':{k:v['status'] for k,v in aligned.items()},
                         'legal_inconsistency_verified':False})
    for query in editions['queries']:
        for identifier in query['unknown_date_versions']:
            rows.append({'id':'edition:'+identifier+':unknown-effective-date','category':'unresolved_effective_date',
                         'version_id':identifier,'status':'requires_publication_evidence',
                         'evidence_kind':'primary_instrument_publication_condition','legal_inconsistency_verified':False})
        if query['status']=='ambiguous_recorded_versions':
            rows.append({'id':'edition:'+str(query['target'])+':ambiguous','category':'competing_recorded_versions',
                         'versions':query['candidate_versions'],'status':'unresolved',
                         'evidence_kind':'executable_version_selector','legal_inconsistency_verified':False})
    # Coalesce identical findings rather than assigning unstable sequential identities.
    unique = {r['id']:r for r in rows}
    for identifier, review in reviews.items():
        if identifier in unique: unique[identifier]['review'] = review
    return {'schema_version':1,'baseline_review':'audit/findings_review.csv',
            'legal_inconsistencies_verified':0,'findings':list(unique.values()),
            'archived_reviews':{k:v for k,v in reviews.items() if k not in unique}}

def build() -> dict:
    verification = read('results/verification.json')
    if not verification['success']: raise ValueError('Verification has not passed')
    for path, expected in verification['source_input_sha256'].items():
        if hashlib.sha256((ROOT/path).read_bytes()).hexdigest()!=expected:
            raise ValueError('Verification is stale for '+path)
    proof = read('results/proof_dependencies.json')
    if proof['violations'] or proof['lean_exit_code']:
        raise ValueError('Proof dependency gate failed')
    tasks = read('handoff/tasks.json'); state = task_progress(tasks)
    declarations = {d['name'] for d in proof['declarations']}
    for task in tasks:
        if task['status']!='complete': continue
        for path in task.get('completion_evidence',{}).get('files',[]):
            if not (ROOT/path).is_file(): raise ValueError('Missing task evidence '+path)
        for name in task.get('completion_evidence',{}).get('declarations',[]):
            if name not in declarations: raise ValueError('Unaudited completion theorem '+name)
    write('results/task_state.json',state)
    editions = read('results/provision_versions.json')
    reviews = read('data/findings/reviews.json')
    findings = finding_registry(read('results/candidates.json'), editions, reviews)
    write('results/findings_registry.json',findings)
    coverage = read('results/coverage.json')
    from build_unified_registry import build as build_unified
    coverage['candidate_formalization_coverage'] = build_unified()
    coverage['edition_coverage'] = editions['metrics']
    coverage['version_selection_general_theorems'] = sum(d['kind']=='theorem' and d['file']=='CanonLaw/Versions/Basic.lean' for d in proof['declarations'])
    coverage['version_selection_scenario_theorems'] = sum(d['kind']=='theorem' and d['file']=='CanonLaw/Versions/Generated.lean' for d in proof['declarations'])
    coverage['partial_semantic_canon_percent'] = round(100*coverage['partial_semantic_canons']/coverage['canons'],6)
    coverage['legal_inconsistencies_verified'] = findings['legal_inconsistencies_verified']
    coverage['persistent_finding_count'] = len(findings['findings'])
    coverage['unresolved_interpretation_count'] = None
    coverage['verified_legal_subdivision_denominator'] = None
    write('results/coverage.json',coverage)
    return {'next_task':state['next_dependency_ready_task'], 'completed_work_items':state['completed_work_items'],
            'persistent_findings':len(findings['findings']), 'partial_semantic_canon_percent':coverage['partial_semantic_canon_percent']}

if __name__ == '__main__': print(json.dumps(build(), indent=2))
