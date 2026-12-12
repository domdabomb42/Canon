import Std

namespace CanonLaw.BookIV.Canon857

/- Canon 857: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary location rule with necessity exception; other specified exceptions separate. -/
def ordinaryPlaceGate (churchOrOratory : Bool) (necessity : Bool) : Bool :=
  (churchOrOratory || necessity)

/-- Sufficient local test: fixing necessity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryPlaceGate_sufficient (churchOrOratory : Bool) :
    ordinaryPlaceGate churchOrOratory true = true := by
  cases churchOrOratory <;> decide

/-- p2: Ordinary parish location or justified departure, not sacramental validity. -/
def ordinaryBaptismParishGate (adultOwnParish : Bool) (infantParentsParish : Bool) (justCause : Bool) : Bool :=
  (adultOwnParish || infantParentsParish || justCause)

/-- Sufficient local test: fixing justCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryBaptismParishGate_sufficient (adultOwnParish : Bool) (infantParentsParish : Bool) :
    ordinaryBaptismParishGate adultOwnParish infantParentsParish true = true := by
  cases adultOwnParish <;> cases infantParentsParish <;> decide

end CanonLaw.BookIV.Canon857
