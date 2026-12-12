import Std

namespace CanonLaw.BookIV.Canon841

/- Canon 841: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Exclusive competence to approve or define sacramental validity requirements. -/
def validityNormCompetence (supremeChurchAuthority : Bool) (validityRequirement : Bool) : Bool :=
  (supremeChurchAuthority && validityRequirement)

/-- Sufficient local test: fixing validityRequirement = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem validityNormCompetence_blocked (supremeChurchAuthority : Bool) :
    validityNormCompetence supremeChurchAuthority false = false := by
  cases supremeChurchAuthority <;> decide

/-- Distinguish rule-making on liceity from exclusive validity competence. -/
def liceityNormCompetence (competentAuthority : Bool) (liceityOrLiturgicalOrder : Bool) : Bool :=
  (competentAuthority && liceityOrLiturgicalOrder)

/-- Sufficient local test: fixing liceityOrLiturgicalOrder = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem liceityNormCompetence_blocked (competentAuthority : Bool) :
    liceityNormCompetence competentAuthority false = false := by
  cases competentAuthority <;> decide

end CanonLaw.BookIV.Canon841
