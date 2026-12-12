"""Apply this stage's candidate fragments and explicit provision mappings.
Not a source fingerprint or whole-provision certification. Run once on prior package.
"""
import csv,json,collections
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]; R=ROOT/'review'
old=list(csv.DictReader((R/'provision-ledger.csv').open()))
oldmap={(int(x['canon']),x['provision']):x for x in old}
existing={(int(a),b):(c,d,e) for a,b,c,d,e in (x.split('|',4) for x in (R/'rules.tsv').read_text().splitlines())}
new=collections.defaultdict(list); lines=[]
remap={'temporaryGovernorAppointmentGate':'maini2','temporaryGovernorInstitutionGate':'maini1','baptismEntrustedFunction':'maini1','funeralEntrustedFunction':'maini5','marriageAssistanceEntrustedFunction':'maini4','eucharisticSundayEntrustedFunction':'maini7','properWorksRight':'maini2','properLifeRight':'maini1','clericalInstituteChurchMinistryRight':'maini3'}
for l in (R/'book-ii-vi-additions.tsv').read_text().splitlines():
    n,p,name,args,expr,note=l.split('|',5);n=int(n);p=remap.get(name,p)
    assert (n,name) not in existing,(n,name)
    lines.append('|'.join([str(n),name,args,expr.strip(),note]));new[n,p].append(name)
    existing[n,name]=(args,expr,note)
with (R/'rules.tsv').open('a') as f:f.write(''.join(l+'\n' for l in lines))
corr=json.loads((R/'reviewed-subdivision-corrections.json').read_text());h=json.loads((R/'historical-subdivision-encoding.json').read_text());enc=''.join(h['encoded'])
# Preserve preambles/paragraph headings and enumerate items individually.
items={525:{'main':2},530:{'main':7},611:{'main':3},1312:{'p1':2},1331:{'p1':6,'p2':5},1333:{'p1':3,'p3':3},1336:{'p2':2,'p3':7,'p4':5},1344:{'main':3},1355:{'p1':2,'p2':3},1356:{'p1':3},1362:{'p1':3},1372:{'main':2},1376:{'p1':2,'p2':2},1379:{'p1':2},1391:{'main':3},1398:{'p1':3}}
for n,spec in items.items():
    historical=h['patterns'][int(enc[2*(n-1):2*n],36)].split(',');cur=[x['provision'] for x in old if int(x['canon'])==n]
    out=[]
    for p in cur:
        if 'i' in p and p.split('i')[0] in spec:continue
        out.append(p)
        if p in spec:out.extend(p+'i'+str(j) for j in range(1,spec[p]+1))
    corr[str(n)]={'historical':historical,'reviewed':out,'basis':'Numbered subdivisions observed in Vatican English and/or Latin web witness; source-version certification pending.'}
(R/'reviewed-subdivision-corrections.json').write_text(json.dumps(corr,indent=2)+'\n')
# Item-specific links for previously existing fragments, rather than treating parent
# clause as evidence of coverage of every numbered item.
links={(525,'maini2'):['temporaryGovernorAppointmentGate'],(530,'maini1'):['baptismEntrustedFunction'],(611,'maini2'):['properWorksRight'],(1331,'p2i2'):['governanceInvalidity'],(1344,'maini1'):['deferPenaltyGate'],(1355,'p2i3'):['bishopConfessionRemissionGate'],(1356,'p1i1'):['preceptAuthorRemissionGate'],(1372,'maini2'):['electionInterferenceOffenceGround'],(1376,'p1i2'):['goodsAdministrationOffenceGround'],(1379,'p1i1'):['nonPriestEucharistOffenceGround'],(1391,'maini3'):['falsePublicDocumentOffenceGround']}
# Review all remaining old single-provision hints for Book II at declaration level.
# Keep the provenance category separate from direct witness review.
source_confirmed={205,248,249,250,251,284,286,302,303,306,308,309,327,328,329,330,331,334,335,336,340,342,343,345,354,356,358,359,360,361,368,369,370,373,376,379,380,422,424,426,434,435,438,451,453,456,457,460,465,467,469,470,472,476,480,496,499,522,523,524,525,530,531,532,575,576,577,578,579,580,581,582,583,584,585,608,611,612,614,615,617,692,693,698,703,704,705,710,711,712,714,718,720,732,734,737,739,740,742,743,745,746}
# Original explicit entries are preserved except when augmented, using a single
# mapping table and an explicit provenance field in the audit reader.
path=R/'books-ii-vii-provision-map.tsv';direct={}
for l in path.read_text().splitlines():
    if not l or l.startswith('#'):continue
    n,p,names,note=l.split('|',3);direct[int(n),p]=(names.split(','),note)
changes=[]
for n in list(range(204,747))+list(range(1311,1400)):
    provisions=corr.get(str(n),{}).get('reviewed',[x['provision'] for x in old if int(x['canon'])==n])
    for p in provisions:
        key=(n,p); prev=oldmap.get(key); prior=direct.get(key); names=list(prior[0]) if prior else (prev['candidate_rules'].split(';') if prev and prev['candidate_rules'] else [])
        if n==1334 and p=='p1':names=[] # historical hint wrongly mapped §2 to §1
        names.extend(links.get(key,[]));names.extend(new.get(key,[]))
        # For parent list heading, attach exactly its item rules as aggregate links.
        if p in items.get(n,{}):
            for j in range(1,items[n][p]+1):
                q=(n,p+'i'+str(j));names.extend(links.get(q,[]));names.extend(new.get(q,[]))
                if q in direct:names.extend(direct[q][0])
        names=list(dict.fromkeys(names))
        if not names: print('UNMAPPED',n,p);continue
        if prior and names==prior[0]:continue
        if n<747 and not prior and n not in source_confirmed:
            note='[candidate_review_only] Existing local declaration inspected for this single subdivision; explicit assignment, not individual bilingual source confirmation; other consequences remain open.'
        elif n<747 and not prior:
            note='Vatican web-witness local candidate link reviewed; no full semantic or legislative-version certification.'
        elif n>=1311:
            note='Revised Book VI Vatican web-witness local candidate link; offence grounds, sanction choice, competence, liability and execution must remain distinct. Not exhaustive.'
        else:note=prior[1]+' Additional candidate rule links reviewed; completeness remains open.'
        direct[key]=(names,note);changes.append({'canon':n,'provision':p,'rules':names,'note':note})
path.write_text(''.join(f'{n}|{p}|{",".join(names)}|{note}\n' for (n,p),(names,note) in sorted(direct.items())))
(R/'books-ii-vi-mapping-changes.json').write_text(json.dumps(changes,indent=2)+'\n')
print('new rules',len(lines),'mapping changes',len(changes))
