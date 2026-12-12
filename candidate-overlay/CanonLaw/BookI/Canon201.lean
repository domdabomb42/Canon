import Std

namespace CanonLaw.BookI.Canon201

/- Canon 201: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann200-203_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: useful time does not run in ignorance or inability; classified intervals. -/
def usefulTimeRuns (aware : Bool) (ableToAct : Bool) : Bool :=
  (aware && ableToAct)

/-- Sufficient local test: fixing ableToAct = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem usefulTimeRuns_blocked (aware : Bool) :
    usefulTimeRuns aware false = false := by
  cases aware <;> decide

/-- §1: continuous time has no interruption. -/
def continuousTimeClassification (uninterrupted : Bool) : Bool :=
  uninterrupted

end CanonLaw.BookI.Canon201
