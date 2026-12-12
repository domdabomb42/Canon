import Std

namespace CanonLaw.BookVII.Canon1459

/- Canon 1459: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: can raise at any stage or grade. -/
def nullityExceptionAnyStage (nullityProducingDefect : Bool) : Bool :=
  nullityProducingDefect

/-- p2: Temporal alternative; prompt resolution remains required. -/
def dilatoryExceptionTimely (beforeJoinder : Bool) (aroseAfterJoinder : Bool) : Bool :=
  (beforeJoinder || aroseAfterJoinder)

/-- Sufficient local test: fixing aroseAfterJoinder = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dilatoryExceptionTimely_sufficient (beforeJoinder : Bool) :
    dilatoryExceptionTimely beforeJoinder true = true := by
  cases beforeJoinder <;> decide

/-- Judge can raise defect independently. -/
def exOfficioNullityDeclarationPermission (nullityProducingDefect : Bool) : Bool :=
  nullityProducingDefect

end CanonLaw.BookVII.Canon1459
