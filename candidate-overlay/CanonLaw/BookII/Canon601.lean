import Std

namespace CanonLaw.BookII.Canon601

/- Canon 601: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Authority and command qualification. -/
def obedienceDuty (assumedObedience : Bool) (legitimateSuperior : Bool) (constitutionConformingCommand : Bool) : Bool :=
  (assumedObedience && legitimateSuperior && constitutionConformingCommand)

/-- Sufficient local test: fixing constitutionConformingCommand = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem obedienceDuty_blocked (assumedObedience : Bool) (legitimateSuperior : Bool) :
    obedienceDuty assumedObedience legitimateSuperior false = false := by
  cases assumedObedience <;> cases legitimateSuperior <;> decide

end CanonLaw.BookII.Canon601
