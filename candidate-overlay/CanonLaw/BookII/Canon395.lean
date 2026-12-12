import Std

namespace CanonLaw.BookII.Canon395

/- Canon 395: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: non-official-duty absence fragment. -/
def ordinaryAbsenceGate (reasonableCause : Bool) (durationWithinMonth : Bool) (noDetriment : Bool) : Bool :=
  (reasonableCause && durationWithinMonth && noDetriment)

/-- Sufficient local test: fixing noDetriment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryAbsenceGate_blocked (reasonableCause : Bool) (durationWithinMonth : Bool) :
    ordinaryAbsenceGate reasonableCause durationWithinMonth false = false := by
  cases reasonableCause <;> cases durationWithinMonth <;> decide

/-- §4: reporting threshold, not vacancy. -/
def reportIllegitimateAbsence (illegitimateAbsence : Bool) (months : Nat) : Bool :=
  (illegitimateAbsence && (decide (months > 6)))

/-- [p1] Even with coadjutor or auxiliary. -/
def diocesanResidenceDuty (diocesanBishop : Bool) : Bool :=
  diocesanBishop

/-- [p3] Separate temporal restriction from ordinary absence limits. -/
def solemnityAbsenceBar (bishop : Bool) (majorListedSolemnity : Bool) (graveUrgentCause : Bool) : Bool :=
  (bishop && majorListedSolemnity && (!graveUrgentCause))

/-- Sufficient local test: fixing graveUrgentCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem solemnityAbsenceBar_blocked (bishop : Bool) (majorListedSolemnity : Bool) :
    solemnityAbsenceBar bishop majorListedSolemnity true = false := by
  cases bishop <;> cases majorListedSolemnity <;> decide

end CanonLaw.BookII.Canon395
