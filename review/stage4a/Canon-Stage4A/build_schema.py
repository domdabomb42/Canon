import json
from pathlib import Path
P=Path(__file__).parent
classes=list(json.loads((P/'taxonomy.json').read_text())['classes'])
def obj(props,required=None):
    return {'type':'object','additionalProperties':False,'properties':props,'required':list(props) if required is None else required}
def enum(*x):return {'enum':list(x)}
def arr(x,minimum=0):return {'type':'array','items':x,'minItems':minimum}
S={'type':'string','minLength':1}; ident={'type':'string','pattern':r'^[A-Za-z][A-Za-z0-9_]*$'}; sha={'type':'string','pattern':'^[a-f0-9]{64}$'}; nat={'type':'integer','minimum':0}
term={'$ref':'#/$defs/term'}; expr={'$ref':'#/$defs/expr'}
terms=[obj({'kind':enum('var'),'name':ident}),obj({'kind':enum('nat'),'value':nat}),obj({'kind':enum('call'),'symbol':ident,'args':arr(term)})]
expressions=[obj({'op':enum('atom'),'symbol':ident,'args':arr(term)}),obj({'op':enum('and','or'),'args':arr(expr,2)}),obj({'op':enum('not'),'arg':expr}),obj({'op':enum('compare'),'relation':enum('lt','le','eq','ge','gt'),'left':term,'right':term}),obj({'op':enum('forall','exists'),'binder':obj({'name':ident,'sort':ident}),'body':expr}),obj({'op':enum('implies','iff'),'left':expr,'right':expr}),obj({'op':enum('true','false')})]
anchor=obj({'provision_id':S,'witness_kind':enum('locked_web','registered_version'),'version_id':{'type':['string','null']},'language':enum('la','en'),'text_sha256':sha,'source_url':{'type':'string','pattern':'^https://'},'start':nat,'end':nat,'span_sha256':sha})
record=obj({'schema_version':enum('4A.1'),'rule_id':{'type':'string','pattern':r'^[A-Za-z][A-Za-z0-9_]*$'},'canon':{'type':'integer','minimum':1,'maximum':1752},'candidate_ids':arr(S),'sources':arr(anchor,1),'class':enum(*classes),'route':enum('template','hybrid','custom','review'),'disposition':enum('draft','blocked','reviewed'),'source_scope':enum('witness_only','recorded_version_only'),'binders':arr(obj({'name':ident,'sort':ident})),'guard':expr,'conclusion':obj({'kind':enum(*classes),'direction':enum('sufficient','necessary','equivalence','defeasible','constitutive','effect','unresolved'),'predicate':expr}),'exceptions':arr(obj({'condition':expr,'target_rule':S,'effect':enum('blocks','overrides','modifies','unresolved'),'source_index':nat})),'dependencies':arr(obj({'target':S,'kind':enum('uses_definition','uses_judgment','exception_to','authority','temporal','procedure','text_reference','external'),'status':enum('proposed','reviewed')})),'assumptions':arr(S),'limitations':arr(S),'unresolved':arr(S),'review':obj({'reviewer':{'type':['string','null']},'source_checked':{'type':'boolean'},'semantics_checked':{'type':'boolean'},'contract_checked':{'type':'boolean'}})})
record.update({'$schema':'https://json-schema.org/draft/2020-12/schema','$id':'urn:lean-canon:stage4a:rule:4A.1','$defs':{'term':{'oneOf':terms},'expr':{'oneOf':expressions}}})
(P/'rule.schema.json').write_text(json.dumps(record,indent=2)+'\n')
