import Std

namespace CanonLaw.BookI.Canon20

/- Canon 20: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Local model of repeal/derogation grounds; later applicability and extent classified; special-law safeguard. -/
def repealGround (later : Bool) (expressRepeal : Bool) (directlyContrary : Bool) (whollyReorders : Bool) (universalOverSpecial : Bool) (expressOverride : Bool) : Bool :=
  (later && (expressRepeal || directlyContrary || whollyReorders) && ((!universalOverSpecial) || expressOverride))

/-- Sufficient local test: fixing later = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem repealGround_blocked (expressRepeal : Bool) (directlyContrary : Bool) (whollyReorders : Bool) (universalOverSpecial : Bool) (expressOverride : Bool) :
    repealGround false expressRepeal directlyContrary whollyReorders universalOverSpecial expressOverride = false := by
  cases expressRepeal <;> cases directlyContrary <;> cases whollyReorders <;> cases universalOverSpecial <;> cases expressOverride <;> decide

/-- Sufficient local test: fixing later = true, whollyReorders = true, expressOverride = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem repealGround_sufficient (expressRepeal : Bool) (directlyContrary : Bool) (universalOverSpecial : Bool) :
    repealGround true expressRepeal directlyContrary true universalOverSpecial true = true := by
  cases expressRepeal <;> cases directlyContrary <;> cases universalOverSpecial <;> decide

end CanonLaw.BookI.Canon20
