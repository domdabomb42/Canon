import Std

namespace CanonLaw.BookVII.Canon1639

/- Canon 1639: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: new cause generally barred; former c1683 exception now corresponds to c1680 §4 (2015). Cross-reference review remains open. -/
def newCauseAppealBar (newCauseOfPetition : Bool) (noApplicableMarriageException : Bool) : Bool :=
  (newCauseOfPetition && noApplicableMarriageException)

/-- Sufficient local test: fixing noApplicableMarriageException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem newCauseAppealBar_blocked (newCauseOfPetition : Bool) :
    newCauseAppealBar newCauseOfPetition false = false := by
  cases newCauseOfPetition <;> decide

/-- p2: Late evidence restrictions apply. -/
def appellateNewProofGate (newProofOnAppeal : Bool) (conditions1600Satisfied : Bool) : Bool :=
  (newProofOnAppeal && conditions1600Satisfied)

/-- Sufficient local test: fixing conditions1600Satisfied = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem appellateNewProofGate_blocked (newProofOnAppeal : Bool) :
    appellateNewProofGate newProofOnAppeal false = false := by
  cases newProofOnAppeal <;> decide

/-- Ordinary appellate issue scope; marriage special rule under 1680 §4. -/
def appellateJoinderSubjectGate (confirmation : Bool) (totalRevision : Bool) (partialRevision : Bool) : Bool :=
  (confirmation || totalRevision || partialRevision)

/-- Sufficient local test: fixing partialRevision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem appellateJoinderSubjectGate_sufficient (confirmation : Bool) (totalRevision : Bool) :
    appellateJoinderSubjectGate confirmation totalRevision true = true := by
  cases confirmation <;> cases totalRevision <;> decide

end CanonLaw.BookVII.Canon1639
