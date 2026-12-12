import Std

namespace CanonLaw.BookIV.Canon1049

/- Canon 1049: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: good-faith omission coverage exception. -/
def omittedImpedimentCoverage (generalDispensation : Bool) (goodFaithOmission : Bool) (notCanon1041Item4 : Bool) (notJudicialForum : Bool) : Bool :=
  (generalDispensation && goodFaithOmission && notCanon1041Item4 && notJudicialForum)

/-- Sufficient local test: fixing notJudicialForum = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem omittedImpedimentCoverage_blocked (generalDispensation : Bool) (goodFaithOmission : Bool) (notCanon1041Item4 : Bool) :
    omittedImpedimentCoverage generalDispensation goodFaithOmission notCanon1041Item4 false = false := by
  cases generalDispensation <;> cases goodFaithOmission <;> cases notCanon1041Item4 <;> decide

/-- p2: Required count for validity under specified irregularity. -/
def homicideAbortionCountValidityGate (dispensationForHomicideOrAbortion : Bool) (countDisclosed : Bool) : Bool :=
  ((!dispensationForHomicideOrAbortion) || countDisclosed)

/-- Sufficient local test: fixing countDisclosed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem homicideAbortionCountValidityGate_sufficient (dispensationForHomicideOrAbortion : Bool) :
    homicideAbortionCountValidityGate dispensationForHomicideOrAbortion true = true := by
  cases dispensationForHomicideOrAbortion <;> decide

/-- p3: Scope extends to all orders. -/
def generalDispensationAllOrders (generalDispensationToReceiveOrders : Bool) : Bool :=
  generalDispensationToReceiveOrders

/-- List every known irregularity and impediment in petition. -/
def dispensationPetitionDisclosureDuty (seekingDispensation : Bool) : Bool :=
  seekingDispensation

/-- Bad-faith omission not covered by general dispensation. -/
def badFaithOmissionBar (generalDispensation : Bool) (badFaithOmission : Bool) : Bool :=
  (generalDispensation && badFaithOmission)

/-- Sufficient local test: fixing badFaithOmission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem badFaithOmissionBar_blocked (generalDispensation : Bool) :
    badFaithOmissionBar generalDispensation false = false := by
  cases generalDispensation <;> decide

end CanonLaw.BookIV.Canon1049
