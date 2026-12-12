"""Merge the individually reviewed IV/VII backlog, preserving old candidate definitions.
Idempotent; old functions listed as superseded are NOT current clause-level links.
"""
import json,re,collections
from pathlib import Path
R=Path(__file__).resolve().parents[1]/'review'
def lines(f): return [l.strip().split('|') for l in (R/f).read_text().splitlines() if l.strip() and not l.startswith('#')]
def dump(f,obj): (R/f).write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n')
base=json.loads((R/'iv-vii-backlog-baseline.json').read_text())
auto={(int(x['canon']),x['provision']):x for x in base if x['source_linkage_status'].startswith('automatic')}
notes={(int(n),p):(status,note) for book in ('iv','vii') for n,p,status,note in lines(f'{book}-automatic-manual-notes.tsv')}
assert set(notes)==set(auto) and len(notes)==404
add=collections.defaultdict(list)
rulefile=R/'rules.tsv'; existing={(int(n),name) for n,name,*_ in lines('rules.tsv')}
with rulefile.open('a') as f:
 for book in ('iv','vii'):
  for n,p,name,args,expr,meaning in lines(f'{book}-automatic-review-additions.tsv'):
   n=int(n);add[n,p].append(name)
   if (n,name) not in existing:
    f.write(f'{n}|{name}|{args}|{expr}|{meaning}\n');existing.add((n,name))
# Four Book IV and two Book VII numbered lists were collapsed by the old parser.
cor=json.loads((R/'reviewed-subdivision-corrections.json').read_text())
new_lists={851:2,1063:4,1131:2,1146:2,1434:2,1438:3}
for n,k in new_lists.items():
 cor[str(n)]={'historical':['main'],'reviewed':['main']+[f'maini{i}' for i in range(1,k+1)],'basis':'Individual Vatican English web-witness review; explicit numbered list; authoritative locked Latin corpus reconciliation still pending.'}
dump('reviewed-subdivision-corrections.json',cor)
# Link item-level rules already present in the earlier package.
for key,name in [((851,'maini1'),'adultPreparationDuty'),((1434,'maini2'),'officialRequestEquivalence'),((1438,'maini1'),'ordinaryMetropolitanAppealRoute')]: add[key].append(name)
# Explicitly prefer the corrected scopes where the earlier candidate was broader or wrong.
override={(934,'p1'):['mandatoryReservationPlace','optionalReservationPlace'],(1018,'p1'):['properBishopLetterCompetence','administratorLetterCompetence'],(1044,'p2'):['illegitimatelyReceivedSimpleExerciseImpediment','psychicIllnessExerciseImpediment'],(961,'p1'):['generalAbsolutionExceptionGate'],(1145,'p2'):['privateInterrogationValidityGate'],(849,'main'):['baptismWashingMatterFormGate']}
# The local validity of private interrogation is not equivalent to liceity or marriage validity.
# Link preexisting combined duties only when they still describe the reviewed provision.
mapfile=R/'books-ii-vii-provision-map.tsv'; direct={(int(n),p):(names.split(','),note) for n,p,names,note in lines('books-ii-vii-provision-map.tsv')}
legacy=[];review=[]
for key,x in sorted(auto.items()):
 n,p=key;status,note=notes[key];old=x['candidate_rules'].split(';') if isinstance(x['candidate_rules'],str) else x['candidate_rules']
 new=list(add.get(key,[])); child=[a for (c,q),names in add.items() if c==n and re.fullmatch(re.escape(p)+r'i\d+',q) for a in names]
 if key in override: active=override[key]+new+child
 elif status=='revise' and new: active=new+child
 else: active=old+new+child
 active=list(dict.fromkeys(active)); assert active,(n,p)
 assert all((n,a) in existing for a in active),(key,active)
 excluded=[a for a in old if a not in active]
 for a in excluded: legacy.append({'canon':n,'provision':p,'legacy_rule':a,'preferred_rules':active,'reason':note,'status':'legacy_partial_or_superseded_not_current_provision_link'})
 direct[key]=(active,'[candidate_review_only] Manual web-witness comparison: '+note+' Original candidate excluded where superseded; no completeness, version or kernel certification.')
 review.append({'canon':n,'provision':p,'assessment':status,'original_rules':old,'active_rules':active,'excluded_legacy_rules':excluded,'note':note,'english_url':x['english_url'],'latin_url':x['latin_url'],'locked_bilingual_verified':False,'all_consequences_formalized':False,'kernel_verified':False})
for key,names in add.items():
 if key in auto:continue
 old,note=direct.get(key,([],'')); prefix='[candidate_review_only] Individual numbered provision or supplemental rule reviewed against web witness. '; direct[key]=(list(dict.fromkeys(old+names)),note if note.startswith(prefix) else prefix+note)
with mapfile.open('w') as f:
 for (n,p),(names,note) in sorted(direct.items()):f.write(f'{n}|{p}|{",".join(names)}|{note}\n')
dump('iv-vii-automatic-manual-review.json',review);dump('iv-vii-legacy-candidate-exclusions.json',legacy)
print('manual records:',len(review),'legacy exclusions:',len(legacy),'added automatic review definitions:',sum(map(len,add.values()))-3)
