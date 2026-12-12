import Std

namespace CanonLaw.BookII.Canon732

/- Canon 732: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann731-746_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- cc.598–602 apply to c.731 §2 societies. -/
def additionalCounselsRulesApply (apostolicSociety : Bool) (assumesCounselsByBond : Bool) : Bool :=
  (apostolicSociety && assumesCounselsByBond)

/-- Sufficient local test: fixing assumesCounselsByBond = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalCounselsRulesApply_blocked (apostolicSociety : Bool) :
    additionalCounselsRulesApply apostolicSociety false = false := by
  cases apostolicSociety <;> decide

/-- cc.578–597 and 606 apply according to society nature independently of counsel bonds. -/
def societyCommonInstituteRulesApply (apostolicSociety : Bool) (naturePermits : Bool) : Bool :=
  (apostolicSociety && naturePermits)

/-- Sufficient local test: fixing naturePermits = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem societyCommonInstituteRulesApply_blocked (apostolicSociety : Bool) :
    societyCommonInstituteRulesApply apostolicSociety false = false := by
  cases apostolicSociety <;> decide

end CanonLaw.BookII.Canon732
