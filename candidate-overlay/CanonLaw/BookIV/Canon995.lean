import Std

namespace CanonLaw.BookIV.Canon995

/- Canon 995: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: inferior authority cannot further delegate indulgence grant without express authorization. -/
def delegationGate (expressApostolicAuthorization : Bool) : Bool :=
  expressApostolicAuthorization

/-- p1: Source of competence to grant indulgences. -/
def indulgenceGrantCompetence (supremeAuthority : Bool) (competenceByLaw : Bool) (papalGrant : Bool) : Bool :=
  (supremeAuthority || competenceByLaw || papalGrant)

/-- Sufficient local test: fixing papalGrant = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem indulgenceGrantCompetence_sufficient (supremeAuthority : Bool) (competenceByLaw : Bool) :
    indulgenceGrantCompetence supremeAuthority competenceByLaw true = true := by
  cases supremeAuthority <;> cases competenceByLaw <;> decide

end CanonLaw.BookIV.Canon995
