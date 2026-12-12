import Std

namespace CanonLaw.BookII.Canon696

/- Canon 696: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: grounds, not sufficient process. -/
def ordinaryOtherDismissalGround (grave : Bool) (external : Bool) (imputable : Bool) (juridicallyProven : Bool) : Bool :=
  (grave && external && imputable && juridicallyProven)

/-- Sufficient local test: fixing juridicallyProven = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryOtherDismissalGround_blocked (grave : Bool) (external : Bool) (imputable : Bool) :
    ordinaryOtherDismissalGround grave external imputable false = false := by
  cases grave <;> cases external <;> cases imputable <;> decide

/-- [p2] Lower gravity allowed by proper law; process still required. -/
def temporaryVowOtherDismissalGround (temporaryVows : Bool) (properLawLesserCause : Bool) : Bool :=
  (temporaryVows && properLawLesserCause)

/-- Sufficient local test: fixing properLawLesserCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporaryVowOtherDismissalGround_blocked (temporaryVows : Bool) :
    temporaryVowOtherDismissalGround temporaryVows false = false := by
  cases temporaryVows <;> decide

end CanonLaw.BookII.Canon696
