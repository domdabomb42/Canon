import Std

namespace CanonLaw.BookII.Canon667

/- Canon 667: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: historical statutory fragment, special law applies. -/
def papalCloisterDuty (nunsMonastery : Bool) (entirelyContemplative : Bool) : Bool :=
  (nunsMonastery && entirelyContemplative)

/-- Sufficient local test: fixing entirelyContemplative = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem papalCloisterDuty_blocked (nunsMonastery : Bool) :
    papalCloisterDuty nunsMonastery false = false := by
  cases nunsMonastery <;> decide

/-- [p1] Cloister adapted to institute, part reserved to members. -/
def religiousHouseCloisterDuty (religiousHouse : Bool) : Bool :=
  religiousHouse

/-- [p4] Bishop entry distinct from admitting others or allowing departure. -/
def bishopCloisterEntryGate (diocesanBishop : Bool) (nunsMonasteryInDiocese : Bool) (justCause : Bool) : Bool :=
  (diocesanBishop && nunsMonasteryInDiocese && justCause)

/-- Sufficient local test: fixing justCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopCloisterEntryGate_blocked (diocesanBishop : Bool) (nunsMonasteryInDiocese : Bool) :
    bishopCloisterEntryGate diocesanBishop nunsMonasteryInDiocese false = false := by
  cases diocesanBishop <;> cases nunsMonasteryInDiocese <;> decide

/-- [p4] Admission of others or departure of nuns; stricter route. -/
def cloisterOtherEntryExitGate (diocesanBishop : Bool) (nunsMonasteryInDiocese : Bool) (graveCause : Bool) (superiorConsent : Bool) (trulyNecessaryPeriod : Bool) : Bool :=
  (diocesanBishop && nunsMonasteryInDiocese && graveCause && superiorConsent && trulyNecessaryPeriod)

/-- Sufficient local test: fixing trulyNecessaryPeriod = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cloisterOtherEntryExitGate_blocked (diocesanBishop : Bool) (nunsMonasteryInDiocese : Bool) (graveCause : Bool) (superiorConsent : Bool) :
    cloisterOtherEntryExitGate diocesanBishop nunsMonasteryInDiocese graveCause superiorConsent false = false := by
  cases diocesanBishop <;> cases nunsMonasteryInDiocese <;> cases graveCause <;> cases superiorConsent <;> decide

/-- [p2] Stricter cloister in contemplative monasteries. -/
def contemplativeStricterCloisterDuty (contemplativeMonastery : Bool) : Bool :=
  contemplativeMonastery

end CanonLaw.BookII.Canon667
