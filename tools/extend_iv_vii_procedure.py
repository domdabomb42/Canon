from pathlib import Path
import csv,json
R=Path(__file__).resolve().parents[1]/'review'
rules={(int(a),b) for a,b,*_ in (l.split('|') for l in (R/'rules.tsv').read_text().splitlines())}
ledger={(int(r['canon']),r['provision']) for r in csv.DictReader((R/'provision-ledger.csv').open())}
p=R/'books-ii-vii-provision-map.tsv'; links={}
for l in p.read_text().splitlines():
 if l and not l.startswith('#'):
  n,pr,names,note=l.split('|',3); links[int(n),pr]=(names.split(','),note)
notes='[candidate_review_only] Explicit local source-linked candidate; source version, exhaustive consequences and kernel checks remain pending.'
add=[]
for l in (R/'book-iv-vii-procedure-followup.tsv').read_text().splitlines():
 n,pr,name,args,expr,note=l.split('|',5); n=int(n); assert (n,pr) in ledger,(n,pr);assert (n,name) not in rules,(n,name)
 add.append('|'.join([str(n),name,args,expr,pr+': '+note])); rules.add((n,name)); prior=links.get((n,pr),([],notes));links[n,pr]=(prior[0]+[name],notes)
parents=[(1044,'p1'),(1078,'p2'),(1105,'p1'),(1425,'p1'),(1445,'p1'),(1445,'p3'),(1600,'p1'),(1645,'p2'),(1658,'p1'),(1718,'p1')]
manual={(961,'p1i1'):['deathGeneralAbsolutionGate'],(961,'p1i2'):['graveNecessityGate'],(1519,'p2'):['newRepresentativeAppointmentDuty'],(1721,'p1'):['accusationPetitionDuty'],(1724,'p2'):['renunciationValidityGate']}
for n,pr in parents:
 manual[n,pr]=list(dict.fromkeys(x for (a,b),(ns,_) in links.items() if a==n and b.startswith(pr+'i') for x in ns))
for (n,pr),ns in manual.items():
 if (n,pr) not in ledger or not ns:continue
 assert all((n,x) in rules for x in ns)
 links[n,pr]=(list(dict.fromkeys(links.get((n,pr),([],notes))[0]+ns)),notes)
with (R/'rules.tsv').open('a') as f:f.write(''.join(l+'\n' for l in add))
p.write_text(''.join(f'{n}|{pr}|{",".join(ns)}|{note}\n' for (n,pr),(ns,note) in sorted(links.items())))
print('followup rules:',len(add))
