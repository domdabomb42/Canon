import Std

namespace CanonLaw.BookIII.Canon816

/- Canon 816: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: alternative authorization. -/
def ecclesiasticalEstablishmentGate (apostolicErection : Bool) (apostolicApproval : Bool) : Bool :=
  (apostolicErection || apostolicApproval)

/-- Sufficient local test: fixing apostolicApproval = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ecclesiasticalEstablishmentGate_sufficient (apostolicErection : Bool) :
    ecclesiasticalEstablishmentGate apostolicErection true = true := by
  cases apostolicErection <;> decide

/-- [p1] Supreme governance reserved to See. -/
def apostolicUniversityGovernanceCompetence (apostolicSee : Bool) (ecclesiasticalUniversityOrFaculty : Bool) : Bool :=
  (apostolicSee && ecclesiasticalUniversityOrFaculty)

/-- Sufficient local test: fixing ecclesiasticalUniversityOrFaculty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem apostolicUniversityGovernanceCompetence_blocked (apostolicSee : Bool) :
    apostolicUniversityGovernanceCompetence apostolicSee false = false := by
  cases apostolicSee <;> decide

/-- [p2] Both own statutes and study plan require Apostolic approval. -/
def ecclesiasticalFacultyStatuteCompliance (ecclesiasticalUniversityOrFaculty : Bool) (statutesApproved : Bool) (studiesPlanApproved : Bool) : Bool :=
  (ecclesiasticalUniversityOrFaculty && statutesApproved && studiesPlanApproved)

/-- Sufficient local test: fixing studiesPlanApproved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ecclesiasticalFacultyStatuteCompliance_blocked (ecclesiasticalUniversityOrFaculty : Bool) (statutesApproved : Bool) :
    ecclesiasticalFacultyStatuteCompliance ecclesiasticalUniversityOrFaculty statutesApproved false = false := by
  cases ecclesiasticalUniversityOrFaculty <;> cases statutesApproved <;> decide

end CanonLaw.BookIII.Canon816
