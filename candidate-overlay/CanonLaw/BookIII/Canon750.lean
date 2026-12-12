import Std

namespace CanonLaw.BookIII.Canon750

/- Canon 750: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann747-755_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: assent of divine and Catholic faith. -/
def divineFaithDuty (inDeposit : Bool) (proposedAsRevealed : Bool) (solemnOrOrdinaryUniversalMagisterium : Bool) : Bool :=
  (inDeposit && proposedAsRevealed && solemnOrOrdinaryUniversalMagisterium)

/-- Sufficient local test: fixing solemnOrOrdinaryUniversalMagisterium = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem divineFaithDuty_blocked (inDeposit : Bool) (proposedAsRevealed : Bool) :
    divineFaithDuty inDeposit proposedAsRevealed false = false := by
  cases inDeposit <;> cases proposedAsRevealed <;> decide

/-- §2: distinguish definitive assent from revealed truth. -/
def definitiveAssentDuty (definitivelyProposed : Bool) (faithOrMorals : Bool) (safeguardsDeposit : Bool) : Bool :=
  (definitivelyProposed && faithOrMorals && safeguardsDeposit)

/-- Sufficient local test: fixing safeguardsDeposit = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem definitiveAssentDuty_blocked (definitivelyProposed : Bool) (faithOrMorals : Bool) :
    definitiveAssentDuty definitivelyProposed faithOrMorals false = false := by
  cases definitivelyProposed <;> cases faithOrMorals <;> decide

/-- §1: avoidance of contradictory teachings. -/
def contraryRevealedDoctrineAvoidance (inDeposit : Bool) (proposedAsRevealed : Bool) (solemnOrOrdinaryUniversalMagisterium : Bool) (contraryDoctrine : Bool) : Bool :=
  (inDeposit && proposedAsRevealed && solemnOrOrdinaryUniversalMagisterium && contraryDoctrine)

/-- Sufficient local test: fixing contraryDoctrine = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contraryRevealedDoctrineAvoidance_blocked (inDeposit : Bool) (proposedAsRevealed : Bool) (solemnOrOrdinaryUniversalMagisterium : Bool) :
    contraryRevealedDoctrineAvoidance inDeposit proposedAsRevealed solemnOrOrdinaryUniversalMagisterium false = false := by
  cases inDeposit <;> cases proposedAsRevealed <;> cases solemnOrOrdinaryUniversalMagisterium <;> decide

/-- §2: doctrinal opposition does not independently prove penal liability. -/
def definitiveRejectionOpposesDoctrine (definitivelyProposed : Bool) (faithOrMorals : Bool) (safeguardsDeposit : Bool) (rejects : Bool) : Bool :=
  (definitivelyProposed && faithOrMorals && safeguardsDeposit && rejects)

/-- Sufficient local test: fixing rejects = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem definitiveRejectionOpposesDoctrine_blocked (definitivelyProposed : Bool) (faithOrMorals : Bool) (safeguardsDeposit : Bool) :
    definitiveRejectionOpposesDoctrine definitivelyProposed faithOrMorals safeguardsDeposit false = false := by
  cases definitivelyProposed <;> cases faithOrMorals <;> cases safeguardsDeposit <;> decide

end CanonLaw.BookIII.Canon750
