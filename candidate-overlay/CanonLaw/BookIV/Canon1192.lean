import Std

namespace CanonLaw.BookIV.Canon1192

/- Canon 1192: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1191-1204_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: public vs private classification. -/
def publicVowClassification (legitimateSuperior : Bool) (acceptsInChurchName : Bool) : Bool :=
  (legitimateSuperior && acceptsInChurchName)

/-- Sufficient local test: fixing acceptsInChurchName = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicVowClassification_blocked (legitimateSuperior : Bool) :
    publicVowClassification legitimateSuperior false = false := by
  cases legitimateSuperior <;> decide

/-- p2: Simple otherwise for an established vow. -/
def solemnVowClassification (recognizedSolemnByChurch : Bool) : Bool :=
  recognizedSolemnByChurch

/-- p3: Personal aspect; may also have real aspect. -/
def personalVowClassification (promisesAction : Bool) : Bool :=
  promisesAction

/-- p3: Real aspect; mixed if both aspects. -/
def realVowClassification (promisesThing : Bool) : Bool :=
  promisesThing

end CanonLaw.BookIV.Canon1192
