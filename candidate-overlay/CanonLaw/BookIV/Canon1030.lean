import Std

namespace CanonLaw.BookIV.Canon1030

/- Canon 1030: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Refusal requires canonical cause; recourse retained. -/
def refusalCanonicalCauseGate (subjectDeacon : Bool) (destinedPresbyterate : Bool) (canonicalCause : Bool) : Bool :=
  (subjectDeacon && destinedPresbyterate && canonicalCause)

/-- Sufficient local test: fixing canonicalCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem refusalCanonicalCauseGate_blocked (subjectDeacon : Bool) (destinedPresbyterate : Bool) :
    refusalCanonicalCauseGate subjectDeacon destinedPresbyterate false = false := by
  cases subjectDeacon <;> cases destinedPresbyterate <;> decide

/-- Preserve recourse according to law even occult cause. -/
def refusalRecourseRight (subjectDeacon : Bool) (deniedPresbyterate : Bool) : Bool :=
  (subjectDeacon && deniedPresbyterate)

/-- Sufficient local test: fixing deniedPresbyterate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem refusalRecourseRight_blocked (subjectDeacon : Bool) :
    refusalRecourseRight subjectDeacon false = false := by
  cases subjectDeacon <;> decide

end CanonLaw.BookIV.Canon1030
