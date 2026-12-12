import Std

namespace CanonLaw.BookIV.Canon860

/- Canon 860: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: private house baptism exception. -/
def privateHouseGate (necessity : Bool) (graveCause : Bool) (ordinaryPermission : Bool) : Bool :=
  (necessity || (graveCause && ordinaryPermission))

/-- Sufficient local test: fixing necessity = false, ordinaryPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateHouseGate_blocked (graveCause : Bool) :
    privateHouseGate false graveCause false = false := by
  cases graveCause <;> decide

/-- Sufficient local test: fixing necessity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateHouseGate_sufficient (graveCause : Bool) (ordinaryPermission : Bool) :
    privateHouseGate true graveCause ordinaryPermission = true := by
  cases graveCause <;> cases ordinaryPermission <;> decide

/-- p2: Hospital baptism exception to ordinary location rule. -/
def hospitalBaptismException (necessity : Bool) (compellingPastoralCause : Bool) (diocesanProvision : Bool) : Bool :=
  (necessity || compellingPastoralCause || diocesanProvision)

/-- Sufficient local test: fixing diocesanProvision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem hospitalBaptismException_sufficient (necessity : Bool) (compellingPastoralCause : Bool) :
    hospitalBaptismException necessity compellingPastoralCause true = true := by
  cases necessity <;> cases compellingPastoralCause <;> decide

end CanonLaw.BookIV.Canon860
