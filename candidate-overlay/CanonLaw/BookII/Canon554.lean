import Std

namespace CanonLaw.BookII.Canon554

/- Canon 554: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: removal discretion. -/
def deanRemovalGate (diocesanBishop : Bool) (justCause : Bool) (prudentJudgment : Bool) : Bool :=
  (diocesanBishop && justCause && prudentJudgment)

/-- Sufficient local test: fixing prudentJudgment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deanRemovalGate_blocked (diocesanBishop : Bool) (justCause : Bool) :
    deanRemovalGate diocesanBishop justCause false = false := by
  cases diocesanBishop <;> cases justCause <;> decide

/-- [p1] Dean office not automatically tied to pastor of particular parish. -/
def deanSelectionGate (bishop : Bool) (priest : Bool) (judgedSuitable : Bool) : Bool :=
  (bishop && priest && judgedSuitable)

/-- Sufficient local test: fixing judgedSuitable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deanSelectionGate_blocked (bishop : Bool) (priest : Bool) :
    deanSelectionGate bishop priest false = false := by
  cases bishop <;> cases priest <;> decide

/-- [p2] Term determined by particular law. -/
def deanFixedTermDuty (vicarForane : Bool) : Bool :=
  vicarForane

end CanonLaw.BookII.Canon554
