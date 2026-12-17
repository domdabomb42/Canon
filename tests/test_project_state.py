import copy
import sys
import unittest
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tools'))
from project_state import finding_registry, task_progress
from audit import DECL

class ProjectStateTests(unittest.TestCase):
    def test_proof_inventory_retains_lean_identifier_suffixes(self):
        self.assertEqual(DECL.match('def unique? (xs : List Nat) := xs').group(2),'unique?')
        self.assertEqual(DECL.match("theorem lemma' : True := by trivial").group(2),"lemma'")
        self.assertEqual(DECL.match('structure Model where').group(1),'structure')
        self.assertEqual(DECL.match('inductive Claim where').group(1),'inductive')

    def test_resume_earliest_unfinished_dependency_ready_leaf(self):
        tasks=[{'id':'parent','status':'in_progress','dependencies':[],'work_item_kind':'aggregate'},
               {'id':'first','status':'complete','dependencies':[]},
               {'id':'second','status':'pending','dependencies':['first']},
               {'id':'third','status':'pending','dependencies':['second']}]
        self.assertEqual(task_progress(tasks)['next_dependency_ready_task'],'second')
        tasks[2]['status']='complete'
        self.assertEqual(task_progress(tasks)['next_dependency_ready_task'],'third')

    def test_invalid_dependency_completion_and_cycles_fail(self):
        with self.assertRaises(ValueError):
            task_progress([{'id':'a','status':'complete','dependencies':['b']},
                           {'id':'b','status':'pending','dependencies':[]}])
        with self.assertRaises(ValueError):
            task_progress([{'id':'a','status':'pending','dependencies':['b']},
                           {'id':'b','status':'pending','dependencies':['a']}])

    def test_finding_identity_survives_display_number_changes(self):
        candidate={'id':'CYCLE-001','category':'circular_reference_not_contradiction',
                   'canons':['1','2'],'detection_rule':'citation_graph','source_urls':['source'],
                   'evidence_kind':'graph_candidate_not_proved'}
        editions={'selected_page_alignments':[],'queries':[]}
        first=finding_registry([candidate],editions,{})
        second=copy.deepcopy(candidate);second['id']='CYCLE-009'
        later=finding_registry([second],editions,{})
        self.assertEqual(first['findings'][0]['id'],later['findings'][0]['id'])
        self.assertEqual(later['legal_inconsistencies_verified'],0)

if __name__=='__main__':unittest.main()
