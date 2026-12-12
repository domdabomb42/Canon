import Std

namespace CanonLaw.BookI.Canon29

/- Canon 29: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann29-34_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- General decree classified as law; legislative regime follows. -/
def isGeneralLegislativeDecree (competentLegislator : Bool) (commonRules : Bool) (communityCapable : Bool) : Bool :=
  (competentLegislator && commonRules && communityCapable)

/-- Sufficient local test: fixing communityCapable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem isGeneralLegislativeDecree_blocked (competentLegislator : Bool) (commonRules : Bool) :
    isGeneralLegislativeDecree competentLegislator commonRules false = false := by
  cases competentLegislator <;> cases commonRules <;> decide

/-- General legislative decree subject to law regime. -/
def lawRegimeApplies (competentLegislator : Bool) (commonRules : Bool) (communityCapable : Bool) : Bool :=
  (competentLegislator && commonRules && communityCapable)

/-- Sufficient local test: fixing communityCapable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lawRegimeApplies_blocked (competentLegislator : Bool) (commonRules : Bool) :
    lawRegimeApplies competentLegislator commonRules false = false := by
  cases competentLegislator <;> cases commonRules <;> decide

end CanonLaw.BookI.Canon29
