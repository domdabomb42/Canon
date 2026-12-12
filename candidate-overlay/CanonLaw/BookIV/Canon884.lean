import Std

namespace CanonLaw.BookIV.Canon884

/- Canon 884: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: may associate priests in particular case. -/
def additionalMinisterGate (bishopOrAuthorizedPriest : Bool) (graveCause : Bool) (particularCase : Bool) : Bool :=
  (bishopOrAuthorizedPriest && graveCause && particularCase)

/-- Sufficient local test: fixing particularCase = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalMinisterGate_blocked (bishopOrAuthorizedPriest : Bool) (graveCause : Bool) :
    additionalMinisterGate bishopOrAuthorizedPriest graveCause false = false := by
  cases bishopOrAuthorizedPriest <;> cases graveCause <;> decide

/-- p1: Bishop to confer personally or arrange another bishop. -/
def bishopConfirmationProvisionDuty (diocesanBishop : Bool) : Bool :=
  diocesanBishop

/-- p1: Necessity-based faculty grant. -/
def necessaryPresbyterGrantGate (diocesanBishop : Bool) (necessity : Bool) (specifiedPresbyter : Bool) : Bool :=
  (diocesanBishop && necessity && specifiedPresbyter)

/-- Sufficient local test: fixing specifiedPresbyter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem necessaryPresbyterGrantGate_blocked (diocesanBishop : Bool) (necessity : Bool) :
    necessaryPresbyterGrantGate diocesanBishop necessity false = false := by
  cases diocesanBishop <;> cases necessity <;> decide

end CanonLaw.BookIV.Canon884
