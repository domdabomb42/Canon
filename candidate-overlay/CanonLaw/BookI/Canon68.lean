import Std

namespace CanonLaw.BookI.Canon68

/- Canon 68: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Apostolic rescript without executor, specified presentation triggers. -/
def mustPresentToOrdinary (apostolic : Bool) (noExecutor : Bool) (letterRequires : Bool) (publicMatter : Bool) (verifyConditions : Bool) : Bool :=
  (apostolic && noExecutor && (letterRequires || publicMatter || verifyConditions))

/-- Sufficient local test: fixing noExecutor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mustPresentToOrdinary_blocked (apostolic : Bool) (letterRequires : Bool) (publicMatter : Bool) (verifyConditions : Bool) :
    mustPresentToOrdinary apostolic false letterRequires publicMatter verifyConditions = false := by
  cases apostolic <;> cases letterRequires <;> cases publicMatter <;> cases verifyConditions <;> decide

/-- Sufficient local test: fixing apostolic = true, noExecutor = true, verifyConditions = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mustPresentToOrdinary_sufficient (letterRequires : Bool) (publicMatter : Bool) :
    mustPresentToOrdinary true true letterRequires publicMatter true = true := by
  cases letterRequires <;> cases publicMatter <;> decide

end CanonLaw.BookI.Canon68
