import Std

namespace CanonLaw.BookII.Canon371

/- Canon 371: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: governance in pontifical name. -/
def apostolicAdministrationGovernance (apostolicAdministrator : Bool) (entrustedCommunity : Bool) : Bool :=
  (apostolicAdministrator && entrustedCommunity)

/-- Sufficient local test: fixing entrustedCommunity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem apostolicAdministrationGovernance_blocked (apostolicAdministrator : Bool) :
    apostolicAdministrationGovernance apostolicAdministrator false = false := by
  cases apostolicAdministrator <;> decide

/-- [p1] Govern in name of pope, not as diocesan bishop by own title. -/
def vicariatePrefectureGovernance (apostolicVicarOrPrefect : Bool) (entrustedPortion : Bool) : Bool :=
  (apostolicVicarOrPrefect && entrustedPortion)

/-- Sufficient local test: fixing entrustedPortion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicariatePrefectureGovernance_blocked (apostolicVicarOrPrefect : Bool) :
    vicariatePrefectureGovernance apostolicVicarOrPrefect false = false := by
  cases apostolicVicarOrPrefect <;> decide

end CanonLaw.BookII.Canon371
