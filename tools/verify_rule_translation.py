"""Independent parser/evaluator of emitted Lean expressions plus finite mutation testing.
Not a Lean parser, elaborator, kernel, or canonical-law verifier. Supports the
restricted generated expression language only; unsupported constructs fail closed.
"""
import ast, collections, itertools, json, re, time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
R=ROOT/'review'
TOKEN=re.compile(r'\s*(?:(&&|\|\||≥|≤|[=<>!*()])|([A-Za-z_][A-Za-z0-9_]*|[0-9]+))')
PRE={'||':1,'&&':2,'=':3,'<':3,'>':3,'≤':3,'≥':3,'*':4}
class Parser:
    def __init__(self,s):
        self.t=[]; i=0
        while i<len(s):
            m=TOKEN.match(s,i)
            if not m: raise ValueError(('token',s,i))
            self.t.append(m[1] or m[2]);i=m.end()
        self.i=0
    def pop(self):
        x=self.t[self.i];self.i+=1;return x
    def peek(self):return self.t[self.i] if self.i<len(self.t) else None
    def expr(self,p=0):
        x=self.pop()
        if x=='!':left=('!',self.expr(5))
        elif x=='decide':left=('decide',self.expr(5))
        elif x=='(':
            left=self.expr();assert self.pop()==')'
        elif x in ('true','false'):left=('literal',x=='true')
        elif x.isdigit():left=('literal',int(x))
        else:left=('var',x)
        while self.peek() in PRE and PRE[self.peek()]>=p:
            op=self.pop();left=(op,left,self.expr(PRE[op]+1))
        return left
    def parse(self):
        a=self.expr(); assert self.i==len(self.t);return a

def evaluate(t,env):
    op=t[0]
    if op=='var':return env[t[1]]
    if op=='literal':return t[1]
    a=evaluate(t[1],env)
    if op=='!':assert type(a) is bool;return not a
    if op=='decide':assert type(a) is bool;return a
    b=evaluate(t[2],env)
    if op in ('&&','||'):
        assert type(a) is bool and type(b) is bool,(op,a,b)
        return a and b if op=='&&' else a or b
    assert type(a) is int and type(b) is int,(op,a,b)
    if op=='*':return a*b
    if op=='=':return a==b
    if op=='<':return a<b
    if op=='>':return a>b
    if op=='≤':return a<=b
    if op=='≥':return a>=b
    raise ValueError(op)

def mutations(t,types):
    op=t[0]; out=[]
    if op=='var' and types[t[1]]=='Bool':out.append(('!',t))
    elif op=='literal' and type(t[1]) is bool:out.append(('literal',not t[1]))
    elif op=='literal' and type(t[1]) is int:out.extend(('literal',n) for n in {max(0,t[1]-1),t[1]+1} if n!=t[1])
    elif op=='!':out.append(t[1])
    elif op in ('&&','||'):
        out.extend([('||' if op=='&&' else '&&',t[1],t[2]),t[1],t[2]])
    elif op in ('<','>','≤','≥','='):
        out.extend((s,t[1],t[2]) for s in ('<','>','≤','≥','=') if s!=op)
    if op not in ('literal','var'):
        for i in range(1,len(t)):
            for replacement in mutations(t[i],types):out.append(t[:i]+(replacement,)+t[i+1:])
    return list(dict.fromkeys(out))

def val(x):return str(x).lower() if type(x) is bool else str(x)

def main():
    index=json.loads((R/'semantic-index.json').read_text(encoding='utf-8')); vectors=json.loads((R/'test-vectors.json').read_text(encoding='utf-8'))
    original=collections.defaultdict(list)
    for v in vectors:original[v['canon'],v['rule']].append(v)
    stats=collections.Counter();weak=[];additional=[];rulechecks=[]
    for record in index:
        n=record['canon']; src=(ROOT/record['lean_file']).read_text(encoding='utf-8');module=record['lean_file'].removesuffix('.lean').replace('/','.')
        for q in record['rules']:
            name=q['name'];args=q['args'];key=n,name; types=dict(args)
            m=re.search(r'^def '+re.escape(name)+r' (.*?) : Bool :=\n  ([^\n]+)$',src,re.M);assert m,key
            emitted_args=re.findall(r'\((\w+) : (Bool|Nat)\)',m[1]);assert emitted_args==[tuple(a) for a in args],key
            tree=Parser(m[2]).parse(); code=compile(ast.parse(q['expression'],mode='eval'),'<spec>','eval')
            constants={x.value for x in ast.walk(ast.parse(q['expression'],mode='eval')) if isinstance(x,ast.Constant) and type(x.value) is int}
            # Add a few independent arithmetic boundary values beyond generator's grid.
            nums=sorted({0,1,2,3,4,5,6,7,8,16,17,18,19,28,29,30,31,49,50,51,98,99,100,101,150,365,1000,*[k+d for k in constants for d in range(-2,3) if k+d>=0]})
            grid=[(False,True) if t=='Bool' else nums for a,t in args]
            envs=[dict(zip(types,vals)) for vals in itertools.product(*grid)]
            expected=[]
            for e in envs:
                y=evaluate(tree,e); z=eval(code,{'__builtins__':{}},e);assert type(y) is bool and y==z,(key,e,y,z);expected.append(y)
            stats['rules_checked']+=1;stats['independent_translation_assignments']+=len(envs)
            # Existing vectors are independently parsed from actual generated Lean source.
            tests=original[key];cases=[(v['inputs'],v['expected']) for v in tests]
            for e,y in cases:assert evaluate(tree,e)==y,(key,e,y)
            stats['original_vectors_checked']+=len(cases)
            new=[]; live=0;killed=0;nodiff=0
            for mutant in mutations(tree,types):
                stats['syntactic_mutants']+=1
                if any(evaluate(mutant,e)!=y for e,y in cases):
                    stats['killed_by_existing_vectors']+=1;killed+=1;continue
                witness=next(((e,y) for e,y in zip(envs,expected) if evaluate(mutant,e)!=y),None)
                if witness is None:
                    stats['no_difference_on_test_grid']+=1;nodiff+=1;continue
                stats['survived_original_vectors']+=1;live+=1
                if not any(evaluate(mutant,e)!=y for e,y in new):new.append(witness)
                assert any(evaluate(mutant,e)!=y for e,y in new)
                stats['killed_after_augmentation']+=1
            if live:weak.append({'canon':n,'rule':name,'surviving_mutants':live,'new_witnesses':len(new)})
            for e,y in new:
                additional.append({'canon':n,'rule':name,'module':module,'inputs':e,'expected':y})
            rulechecks.append({'canon':n,'rule':name,'assignments':len(envs),'original_vectors':len(cases),'killed_by_original':killed,'surviving_original':live,'no_difference_on_grid':nodiff,'added_vectors':len(new)})
    stats['additional_witnesses']=len(additional);stats['rules_with_weak_original_vectors']=len(weak)
    # Source-independent fixture file: witnesses discovered by evaluating modified
    # actual Lean bodies; output is a proof obligation, not an elaboration result.
    imports=sorted({x['module'] for x in additional}); lines=['/- Mutation-derived synthetic boundary witnesses, uncompiled. -/']+['import '+x for x in imports]+['']
    for x in additional:
        lines.append('example : '+x['module']+'.'+x['rule']+' '+' '.join(val(v) for v in x['inputs'].values())+' = '+val(x['expected'])+' := by decide')
    (ROOT/'tests/fixtures/mutation_witnesses.lean').write_text('\n'.join(lines)+'\n')
    (R/'mutation-witnesses.json').write_text(json.dumps(additional,indent=2)+'\n');(R/'translation-rule-checks.json').write_text(json.dumps(rulechecks,indent=2)+'\n')
    report={**stats,'scope':'Restricted expression parser comparison and finite mutation tests only; no kernel or legal proof. No-difference mutants are not certified equivalent on unbounded Nat inputs.','weak_rules':weak}
    (R/'translation-mutation-report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(stats),indent=2))
if __name__=='__main__':main()
