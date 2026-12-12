import Std

namespace CanonLaw.BookII.Canon733

/- Canon 733: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann731-746_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: erection procedure. -/
def houseErectionGate (competentSocietyAuthority : Bool) (priorWrittenBishopConsent : Bool) : Bool :=
  (competentSocietyAuthority && priorWrittenBishopConsent)

/-- Sufficient local test: fixing priorWrittenBishopConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem houseErectionGate_blocked (competentSocietyAuthority : Bool) :
    houseErectionGate competentSocietyAuthority false = false := by
  cases competentSocietyAuthority <;> decide

/-- [p2] Right to at least an oratory for Eucharist celebration/reservation. -/
def societyOratoryRight (bishopConsentToHouseErection : Bool) : Bool :=
  bishopConsentToHouseErection

end CanonLaw.BookII.Canon733
