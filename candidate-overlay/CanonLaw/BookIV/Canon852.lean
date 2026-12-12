import Std

namespace CanonLaw.BookIV.Canon852

/- Canon 852: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §2: infant baptism rules extend to persons not responsible for themselves. -/
def infantRuleExtension (lacksUseOfReason : Bool) : Bool :=
  lacksUseOfReason

/-- p1: Adult baptism discipline extends to a person beyond infancy with use of reason. -/
def adultBaptismNormsApply (pastInfancy : Bool) (useOfReason : Bool) : Bool :=
  (pastInfancy && useOfReason)

/-- Sufficient local test: fixing useOfReason = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem adultBaptismNormsApply_blocked (pastInfancy : Bool) :
    adultBaptismNormsApply pastInfancy false = false := by
  cases pastInfancy <;> decide

/-- Juridically adjudicated non sui compos; applies infant baptism rules. -/
def nonSuiComposInfantTreatment (notResponsibleForSelf : Bool) : Bool :=
  notResponsibleForSelf

end CanonLaw.BookIV.Canon852
