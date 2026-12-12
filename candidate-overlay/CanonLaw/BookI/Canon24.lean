import Std

namespace CanonLaw.BookI.Canon24

/- Canon 24: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann23-28_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: exclusion from force; express rejection defeats reasonableness. -/
def customBlocked (contraryDivine : Bool) (contraryOrBeyond : Bool) (reasonable : Bool) (expresslyRejected : Bool) : Bool :=
  (contraryDivine || (contraryOrBeyond && ((!reasonable) || expresslyRejected)))

/-- Sufficient local test: fixing contraryDivine = false, contraryOrBeyond = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem customBlocked_blocked (reasonable : Bool) (expresslyRejected : Bool) :
    customBlocked false false reasonable expresslyRejected = false := by
  cases reasonable <;> cases expresslyRejected <;> decide

/-- Sufficient local test: fixing contraryDivine = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem customBlocked_sufficient (contraryOrBeyond : Bool) (reasonable : Bool) (expresslyRejected : Bool) :
    customBlocked true contraryOrBeyond reasonable expresslyRejected = true := by
  cases contraryOrBeyond <;> cases reasonable <;> cases expresslyRejected <;> decide

/-- §1: irrespective of duration or special approval. -/
def divineConflictBarsCustom (contraryDivine : Bool) : Bool :=
  contraryDivine

/-- §2: distinct classification, not merely a failed duration gate. -/
def reprobationDefeatsReasonableness (expresslyRejected : Bool) : Bool :=
  expresslyRejected

end CanonLaw.BookI.Canon24
