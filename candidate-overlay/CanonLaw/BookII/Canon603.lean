import Std

namespace CanonLaw.BookII.Canon603

/- Canon 603: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: juridical recognition. -/
def recognizedHermitGate (publicThreeCounsels : Bool) (beforeDiocesanBishop : Bool) (sacredBond : Bool) (properLifeProgram : Bool) (underBishopDirection : Bool) : Bool :=
  (publicThreeCounsels && beforeDiocesanBishop && sacredBond && properLifeProgram && underBishopDirection)

/-- Sufficient local test: fixing underBishopDirection = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem recognizedHermitGate_blocked (publicThreeCounsels : Bool) (beforeDiocesanBishop : Bool) (sacredBond : Bool) (properLifeProgram : Bool) :
    recognizedHermitGate publicThreeCounsels beforeDiocesanBishop sacredBond properLifeProgram false = false := by
  cases publicThreeCounsels <;> cases beforeDiocesanBishop <;> cases sacredBond <;> cases properLifeProgram <;> decide

/-- [p1] Recognition of eremitic life; juridic consecration under §2 is separate. -/
def eremiticLifeRecognition (faithful : Bool) (eremiticWayOfLife : Bool) : Bool :=
  (faithful && eremiticWayOfLife)

/-- Sufficient local test: fixing eremiticWayOfLife = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem eremiticLifeRecognition_blocked (faithful : Bool) :
    eremiticLifeRecognition faithful false = false := by
  cases faithful <;> decide

end CanonLaw.BookII.Canon603
