import Std

namespace CanonLaw.BookII.Canon207

/- Canon 207: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann204-207_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: consecrated state among clerics or lay faithful; no inference of hierarchical office. -/
def consecratedStateRoute (faithful : Bool) (evangelicalCounsels : Bool) (recognizedSacredBonds : Bool) : Bool :=
  (faithful && evangelicalCounsels && recognizedSacredBonds)

/-- Sufficient local test: fixing recognizedSacredBonds = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consecratedStateRoute_blocked (faithful : Bool) (evangelicalCounsels : Bool) :
    consecratedStateRoute faithful evangelicalCounsels false = false := by
  cases faithful <;> cases evangelicalCounsels <;> decide

/-- §1: lay in the hierarchical classification, not exclusion from consecrated life. -/
def layClassification (faithful : Bool) (sacredMinister : Bool) : Bool :=
  (faithful && (!sacredMinister))

/-- Sufficient local test: fixing sacredMinister = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layClassification_blocked (faithful : Bool) :
    layClassification faithful true = false := by
  cases faithful <;> decide

/-- [p1] Classification in the hierarchical order; no test for valid ordination. -/
def clericClassification (faithful : Bool) (sacredMinister : Bool) : Bool :=
  (faithful && sacredMinister)

/-- Sufficient local test: fixing sacredMinister = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericClassification_blocked (faithful : Bool) :
    clericClassification faithful false = false := by
  cases faithful <;> decide

/-- [p2] No hierarchical office follows solely from this status; existing clerical office unaffected. -/
def consecrationNotHierarchicalOffice (consecratedState : Bool) (claimedOfficeSolelyFromState : Bool) : Bool :=
  (consecratedState && claimedOfficeSolelyFromState)

/-- Sufficient local test: fixing claimedOfficeSolelyFromState = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consecrationNotHierarchicalOffice_blocked (consecratedState : Bool) :
    consecrationNotHierarchicalOffice consecratedState false = false := by
  cases consecratedState <;> decide

end CanonLaw.BookII.Canon207
