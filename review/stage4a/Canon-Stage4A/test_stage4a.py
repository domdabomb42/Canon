import json,tempfile,unittest,sys
from pathlib import Path
from unittest.mock import patch
import jsonschema
import stage4a as s
from render import render_record
class Test(unittest.TestCase):
    def test_book(self):
        self.assertEqual([s.book(n) for n in (1,203,204,746,747,833,834,1253,1254,1310,1311,1399,1400,1752)],[1,1,2,2,3,3,4,4,5,5,6,6,7,7])
    def test_schema(self):jsonschema.Draft202012Validator.check_schema(s.load(s.HERE/'rule.schema.json'))
    def test_duplicate(self):
        with self.assertRaises(ValueError):s.unique([{'id':'a'},{'id':'a'}],lambda x:x['id'])
    def test_renderer(self):
        reg={'symbols':[{'id':'major','lean_name':'Foo.major'}],'lean_sorts':{'Nat':'Nat'}}
        v={'kind':'var','name':'age'}; pred={'op':'atom','symbol':'major','args':[v]}; guard={'op':'compare','relation':'ge','left':v,'right':{'kind':'nat','value':18}}
        r={'rule_id':'test','binders':[{'name':'age','sort':'Nat'}],'guard':guard,'conclusion':{'direction':'necessary','predicate':pred}}
        self.assertIn('(«Foo».«major» «age») → («age» ≥ 18)',render_record(r,reg))
        r['conclusion']['direction']='equivalence';self.assertIn('↔',render_record(r,reg))
        reg['symbols'][0]['lean_name']='Foo; axiom bad'
        with self.assertRaises(ValueError):render_record(r,reg)
    def test_validator_fail_closed(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);text='synthetic witness';h=s.digest(text);url='https://example.invalid/fixture';pid='CIC:97:p1'
            key=(pid,'locked_web',None,'la',h,url);a={'provision_id':pid,'witness_kind':'locked_web','version_id':None,'language':'la','text_sha256':h,'source_url':url,'start':0,'end':len(text),'span_sha256':h};r={'schema_version':'4A.1','rule_id':'r','canon':97,'candidate_ids':[],'sources':[a],'class':'classification','route':'template','disposition':'draft','source_scope':'witness_only','binders':[{'name':'age','sort':'Nat'}],'guard':{'op':'compare','relation':'ge','left':{'kind':'var','name':'age'},'right':{'kind':'nat','value':18}},'conclusion':{'kind':'classification','direction':'equivalence','predicate':{'op':'atom','symbol':'major','args':[{'kind':'var','name':'age'}]}},'exceptions':[],'dependencies':[],'assumptions':[],'limitations':['synthetic test'],'unresolved':[],'review':{'reviewer':None,'source_checked':False,'semantics_checked':False,'contract_checked':False}}
            reg={'sorts':['Nat','Prop'],'symbols':[{'id':'major','arg_sorts':['Nat'],'return_sort':'Prop','status':'unbound','lean_name':None}]};s.dump(p/'symbols.json',reg)
            with patch.object(s,'read_inventory',return_value=([],{})),patch.object(s,'local_sources',return_value={key:{'text':text}}):
                s.dump(p/'ir.json',[r]);self.assertEqual(s.validate(p,p/'ir.json',p/'symbols.json',p/'receipt.json'),0);self.assertFalse(s.load(p/'receipt.json')['template_candidates_for_lean_review'])
                r['disposition']='reviewed';s.dump(p/'ir.json',[r]);self.assertEqual(s.validate(p,p/'ir.json',p/'symbols.json',p/'receipt.json'),1)
                r['disposition']='draft';r['sources'][0]['span_sha256']='0'*64;s.dump(p/'ir.json',[r]);self.assertEqual(s.validate(p,p/'ir.json',p/'symbols.json',p/'receipt.json'),1)
if __name__=='__main__':unittest.main()
