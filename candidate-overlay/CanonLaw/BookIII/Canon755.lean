import Std

namespace CanonLaw.BookIII.Canon755

/- Canon 755: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann747-755_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: practical norms under supreme authority. -/
def ecumenicalNormGate (bishopOrConference : Bool) (withinCompetence : Bool) (supremeNormsObserved : Bool) : Bool :=
  (bishopOrConference && withinCompetence && supremeNormsObserved)

/-- Sufficient local test: fixing supremeNormsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ecumenicalNormGate_blocked (bishopOrConference : Bool) (withinCompetence : Bool) :
    ecumenicalNormGate bishopOrConference withinCompetence false = false := by
  cases bishopOrConference <;> cases withinCompetence <;> decide

/-- §1: primary competence, not exclusion of lower authority. -/
def universalEcumenicalDirection (collegeOfBishops : Bool) (apostolicSee : Bool) : Bool :=
  (collegeOfBishops || apostolicSee)

/-- Sufficient local test: fixing apostolicSee = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universalEcumenicalDirection_sufficient (collegeOfBishops : Bool) :
    universalEcumenicalDirection collegeOfBishops true = true := by
  cases collegeOfBishops <;> decide

end CanonLaw.BookIII.Canon755
