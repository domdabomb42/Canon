import Std

namespace CanonLaw.BookIV.Canon880

/- Canon 880: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: chrism consecrated by bishop even if priest administers. -/
def chrismConsecrationGate (bishopConsecrated : Bool) : Bool :=
  bishopConsecrated

/-- p1: Ritual requirements; not independently sufficient for validity. -/
def confirmationPrescribedRiteGate (foreheadChrism : Bool) (handImposition : Bool) (prescribedWords : Bool) : Bool :=
  (foreheadChrism && handImposition && prescribedWords)

/-- Sufficient local test: fixing prescribedWords = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem confirmationPrescribedRiteGate_blocked (foreheadChrism : Bool) (handImposition : Bool) :
    confirmationPrescribedRiteGate foreheadChrism handImposition false = false := by
  cases foreheadChrism <;> cases handImposition <;> decide

end CanonLaw.BookIV.Canon880
