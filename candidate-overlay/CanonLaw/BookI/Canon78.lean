import Std

namespace CanonLaw.BookI.Canon78

/- Canon 78: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: rebuttable presumption only. -/
def perpetuityPresumed (contraryProven : Bool) : Bool :=
  (!contraryProven)

/-- §2: personal privilege ceases at death. -/
def personalCeases (personal : Bool) (holderDies : Bool) : Bool :=
  (personal && holderDies)

/-- Sufficient local test: fixing holderDies = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem personalCeases_blocked (personal : Bool) :
    personalCeases personal false = false := by
  cases personal <;> decide

/-- §3: real privilege ceases on total destruction. -/
def realCeases (real : Bool) (completeDestruction : Bool) : Bool :=
  (real && completeDestruction)

/-- Sufficient local test: fixing completeDestruction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem realCeases_blocked (real : Bool) :
    realCeases real false = false := by
  cases real <;> decide

/-- §3: restoration within 50 canonical years; actual deadline and endpoint adjudicated. -/
def localRevives (localPrivilege : Bool) (restored : Bool) (withinFiftyYears : Bool) : Bool :=
  (localPrivilege && restored && withinFiftyYears)

/-- Sufficient local test: fixing withinFiftyYears = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem localRevives_blocked (localPrivilege : Bool) (restored : Bool) :
    localRevives localPrivilege restored false = false := by
  cases localPrivilege <;> cases restored <;> decide

end CanonLaw.BookI.Canon78
