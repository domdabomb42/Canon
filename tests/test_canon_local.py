import unittest
import tempfile
import subprocess
from pathlib import Path
from unittest.mock import patch
from canon_local.pipeline import validate, align, verify_lean, book_of, process, select_pending
from canon_local.candidate import validate_candidate, safe_for_lean
from canon_local.constrained import validate as validate_ast, generate as generate_ast
from canon_local.agentic import run_agent, run_batch
from canon_local.triage import collect_tasks


class LocalPipelineTests(unittest.TestCase):
    def test_triage_preserves_qwen_blockers_and_source_issue(self):
        import json
        source={"canon":204,"clause":"p1","latin_text":"Latin witness",
                "witness_sha256":"hash","source_version_certified":False}
        with tempfile.TemporaryDirectory() as temp:
            base=Path(temp)
            folder=base/"checkpoints/canon204-p1";folder.mkdir(parents=True)
            (folder/"agent-status.json").write_text(json.dumps({
                "key":"canon204-p1","classification":"unsupported","success":False,
                "rounds":[{"blockers":["scope ambiguous"]},{"error":"invalid Lean"}]}),encoding="utf-8")
            issues={"canon204-p1":[{"local_witness_sha256":"hash","issue":"source mismatch"}]}
            tasks=collect_tasks(base,{"canon204-p1":source},issues)
            self.assertEqual(len(tasks),1)
            self.assertEqual(tasks[0]["qwen_blockers"],["scope ambiguous"])
            self.assertEqual(tasks[0]["validation_errors"],["invalid Lean"])
            self.assertEqual(tasks[0]["source_issues"][0]["issue"],"source mismatch")
            self.assertFalse(tasks[0]["legislative_applicability_certified"])

    def test_agent_batch_records_early_failure_for_codex(self):
        import json
        source={"canon":204,"clause":"p1","latin_text":"Latin witness",
                "witness_sha256":"hash"}
        class Client:
            model="qwen3.5:4b"
            def check(self):pass
        with tempfile.TemporaryDirectory() as temp, \
             patch("canon_local.agentic.BASE",Path(temp)), \
             patch("canon_local.agentic.load_work",return_value=[(204,{"id":"p1"})]), \
             patch("canon_local.agentic.source_record",return_value=source), \
             patch("canon_local.agentic.run_agent",side_effect=ValueError("bad mapping")):
            result=run_batch(2,1,Client())
            self.assertEqual(result["failed"],1)
            path=Path(temp)/"checkpoints/canon204-p1/agent-status.json"
            status=json.loads(path.read_text(encoding="utf-8"))
            self.assertEqual(status["rounds"][0]["error"],"bad mapping")

    def test_schema_and_exact_witness(self):
        ir={"kind":"conditional","source_quote":"Canones huius", "premises":[],
            "consequences":[],"exceptions":[],"authority_requirements":[],
            "dependencies":[],"cross_references":[],"ambiguities":[],"template":"unsupported"}
        self.assertEqual(validate(ir),ir)
        source={"latin_text":"Canones huius Codicis", "witness_sha256":"hash"}
        self.assertTrue(align(ir,source)["exact_latin_quote"])
        ir["source_quote"]="invented"
        with self.assertRaises(ValueError):align(ir,source)

    def test_generic_interface_rejected(self):
        source={"canon":204,"clause":"p1","latin_text":"Lex conditionem ponit."}
        candidate={"supported":True,"source_quote":"Lex", "blockers":[],
                   "declarations":[{"name":"Canon204_p1_rule","source_quote":"Lex","role":"definition"}],
                   "lean_code":"import Std\nset_option autoImplicit false\nnamespace CanonLaw.LocalQwen\ndef Canon204_p1_rule (premise consequence : Prop) : Prop := premise → consequence\nend CanonLaw.LocalQwen\n"}
        with self.assertRaises(ValueError):validate_candidate(candidate,source)
        with self.assertRaises(ValueError):safe_for_lean("import Std\n#eval IO.println \"unsafe\"\n")
        self.assertEqual(book_of(204),2)

    def test_checkpoint_skips_second_inference(self):
        clause={"id":"p1","latin_text":"Lex conditionem ponit.","english_text":None}
        ir={"kind":"conditional","source_quote":"Lex conditionem","premises":[],
            "consequences":[],"exceptions":[],"authority_requirements":[],
            "dependencies":[],"cross_references":[],"ambiguities":[],"template":"unsupported"}
        class Client:
            calls=0
            predict=768
            def generate_json(self,*_,**__):
                self.calls+=1
                if self.calls==1:return ir,{"elapsed_seconds":1,"attempts":1}
                if self.calls==2:return {"supported":False,"predicates":[],"rules":[],"blockers":["not representable"]},{"elapsed_seconds":1,"attempts":1}
                return {"supported":False,"source_quote":"Lex","lean_code":"","declarations":[],"blockers":["not established"]},{"elapsed_seconds":1,"attempts":1}
        client=Client()
        with tempfile.TemporaryDirectory() as temp, patch("canon_local.pipeline.BASE",Path(temp)), \
             patch("canon_local.pipeline.verify_lean",return_value=(True,True,"")):
            first=process(204,clause,client)
            second=process(204,clause,client)
            self.assertEqual(first["classification"],"unsupported")
            self.assertEqual(first,second)
            self.assertEqual(client.calls,3)

    def test_clause_specific_candidate_compiles_and_is_audited(self):
        source={"canon":208,"clause":"main","latin_text":"vera viget quoad dignitatem et actionem aequalitas"}
        code=("import Std\nset_option autoImplicit false\nnamespace CanonLaw.LocalQwen\n"
              "def Canon208_main_Equality (Person : Type) (faithful : Person → Prop) "
              "(equalDignity : Person → Person → Prop) : Prop :=\n"
              "  ∀ p q, faithful p → faithful q → equalDignity p q\n"
              "theorem Canon208_main_applies (Person : Type) (faithful : Person → Prop) "
              "(equalDignity : Person → Person → Prop) (rule : Canon208_main_Equality Person faithful equalDignity) "
              "(p q : Person) (hp : faithful p) (hq : faithful q) : equalDignity p q :=\n"
              "  rule p q hp hq\nend CanonLaw.LocalQwen\n")
        candidate={"supported":True,"source_quote":"vera viget","lean_code":code,"blockers":[],
                   "declarations":[{"name":"Canon208_main_Equality","source_quote":"vera viget","role":"definition"},
                                   {"name":"Canon208_main_applies","source_quote":"vera viget","role":"theorem"}]}
        validate_candidate(candidate,source)
        with tempfile.TemporaryDirectory() as temp:
            path=Path(temp)/"Smoke.lean"
            path.write_text(code,encoding="utf-8")
            compiled,audited,output=verify_lean(path)
            self.assertTrue(compiled,output)
            self.assertTrue(audited,output)

    def test_bounded_selection_skips_current_checkpoint(self):
        clauses=[{"id":"p1","latin_text":"Prima."},{"id":"p2","latin_text":"Secunda."}]
        class Client:
            predict=768
            def generate_json(self,*_,**__):
                if not hasattr(self,"calls"):self.calls=0
                self.calls+=1
                if self.calls==2:return {"supported":False,"predicates":[],"rules":[],"blockers":["not representable"]},{"elapsed_seconds":1,"attempts":1}
                if self.calls==3:return {"supported":False,"source_quote":"Prima.","lean_code":"","declarations":[],"blockers":["not established"]},{"elapsed_seconds":1,"attempts":1}
                return {"kind":"conditional","source_quote":"Prima.","premises":[],
                        "consequences":[],"exceptions":[],"authority_requirements":[],
                        "dependencies":[],"cross_references":[],"ambiguities":[],
                        "template":"unsupported"},{"elapsed_seconds":1,"attempts":1}
        with tempfile.TemporaryDirectory() as temp, patch("canon_local.pipeline.BASE",Path(temp)), \
             patch("canon_local.pipeline.verify_lean",return_value=(True,True,"")), \
             patch("canon_local.pipeline.load_work",return_value=[(204,c) for c in clauses]):
            process(204,clauses[0],Client())
            self.assertEqual(select_pending([2],1)[0][1]["id"],"p2")

    def test_constrained_rule_direction_and_source(self):
        source={"canon":437,"clause":"p3","latin_text":"Metropolita, si ad aliam sedem metropolitanam transferatur, novo indiget pallio.",
                "witness_sha256":"test"}
        ast={"supported":True,"blockers":[],"predicates":[
            {"name":"transferredToAnotherMetropolitanSee","source_quote":"ad aliam sedem metropolitanam transferatur","meaning":"transfer"},
            {"name":"needsNewPallium","source_quote":"novo indiget pallio","meaning":"need"}],
            "rules":[{"name":"newPalliumAfterTransfer","premises":["transferredToAnotherMetropolitanSee"],
                      "conclusion":"needsNewPallium","source_quote":"si ad aliam sedem metropolitanam transferatur, novo indiget pallio",
                      "direction":"sufficient"}]}
        code=generate_ast(source,validate_ast(ast,source))
        self.assertIn("f.transferredToAnotherMetropolitanSee p) → (f.needsNewPallium p",code)
        with tempfile.TemporaryDirectory() as temp:
            path=Path(temp)/"Rule.lean";path.write_text(code,encoding="utf-8")
            compiled,audited,output=verify_lean(path)
            self.assertTrue(compiled,output);self.assertTrue(audited,output)
        ast["rules"][0]["source_quote"]="invented"
        with self.assertRaises(ValueError):validate_ast(ast,source)
        ast["rules"][0]["source_quote"]="si ad aliam sedem metropolitanam transferatur, novo indiget pallio"
        ast["rules"][0]["direction"]="necessary"
        with self.assertRaises(ValueError):validate_ast(ast,source)

    def test_process_accepts_only_clause_specific_ast(self):
        clause={"id":"p3","latin_text":"Metropolita, si ad aliam sedem metropolitanam transferatur, novo indiget pallio."}
        ir={"kind":"conditional","source_quote":"si ad aliam sedem metropolitanam transferatur, novo indiget pallio",
            "premises":[],"consequences":[],"exceptions":[],"authority_requirements":[],
            "dependencies":[],"cross_references":[],"ambiguities":[],"template":"unsupported"}
        ast={"supported":True,"blockers":[],"predicates":[
            {"name":"Metropolita","source_quote":"Metropolita","meaning":"metropolitan"},
            {"name":"transfer","source_quote":"ad aliam sedem metropolitanam transferatur","meaning":"transfer"},
            {"name":"needPallium","source_quote":"novo indiget pallio","meaning":"need"}],
            "rules":[{"name":"afterTransfer","premises":["Metropolita","transfer"],
                      "conclusion":"needPallium","source_quote":"si ad aliam sedem metropolitanam transferatur, novo indiget pallio",
                      "direction":"sufficient"}]}
        class Client:
            predict=768
            calls=0
            def generate_json(self,*_,**__):
                self.calls+=1
                return (ir if self.calls==1 else ast),{"elapsed_seconds":1,"attempts":1}
        client=Client()
        with tempfile.TemporaryDirectory() as temp, patch("canon_local.pipeline.BASE",Path(temp)), \
             patch("canon_local.pipeline.verify_lean",return_value=(True,True,"")):
            result=process(437,clause,client)
            self.assertEqual(result["candidate_method"],"constrained_ast")
            self.assertTrue(result["lean_compiled"])
            self.assertEqual(client.calls,2)

    def test_agent_revises_from_lean_feedback(self):
        source={"canon":437,"book":2,"clause":"p3",
                "latin_text":"Metropolita, si ad aliam sedem metropolitanam transferatur, novo indiget pallio.",
                "english_text":None,"source_version_id":None,"witness_sha256":"test"}
        ir={"kind":"conditional","source_quote":"Metropolita","premises":[],"consequences":[],
            "exceptions":[],"authority_requirements":[],"dependencies":[],"cross_references":[],
            "ambiguities":[],"template":"unsupported"}
        code=("import Std\nset_option autoImplicit false\nnamespace CanonLaw.LocalQwen\n"
              "def Canon437_p3_TransferNeedsPallium (Person : Type) "
              "(transferred needsNewPallium : Person → Prop) : Prop := "
              "∀ p, transferred p → needsNewPallium p\nend CanonLaw.LocalQwen\n")
        candidate={"supported":True,"source_quote":"novo indiget pallio","lean_code":code,
                   "declarations":[{"name":"Canon437_p3_TransferNeedsPallium",
                                    "source_quote":"novo indiget pallio","role":"definition"}],"blockers":[]}
        class Client:
            model="qwen3.5:4b";predict=768;context=2048;calls=0
            def generate_json(self,prompt,*_,**__):
                self.calls+=1
                if self.calls==2:self.feedback_seen="Lean compiler" in prompt
                return candidate,{"elapsed_seconds":1,"attempts":1}
        client=Client()
        with tempfile.TemporaryDirectory() as temp, patch("canon_local.agentic.BASE",Path(temp)), \
             patch("canon_local.pipeline.BASE",Path(temp)), \
             patch("canon_local.agentic.source_record",return_value=source), \
             patch("canon_local.agentic.verify_lean",side_effect=[(False,False,"Lean compiler error"),(True,True,"no axioms")]):
            folder=Path(temp)/"checkpoints/canon437-p3";folder.mkdir(parents=True)
            (folder/"ir.json").write_text(__import__("json").dumps(ir),encoding="utf-8")
            result=run_agent(437,{"id":"p3"},client,max_rounds=3)
            self.assertTrue(result["success"])
            self.assertEqual(len(result["rounds"]),2)
            self.assertTrue(client.feedback_seen)


if __name__=="__main__":unittest.main()
