import Std

namespace CanonLaw.BookII.Canon313

/- Canon 313: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Personality constituted through decree of erection; mission as required. -/
def publicAssociationPersonality (publicAssociation : Bool) (competentErectionDecree : Bool) : Bool :=
  (publicAssociation && competentErectionDecree)

/-- Sufficient local test: fixing competentErectionDecree = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicAssociationPersonality_blocked (publicAssociation : Bool) :
    publicAssociationPersonality publicAssociation false = false := by
  cases publicAssociation <;> decide

/-- [main] Mission to act in Church's name as needed; not unbounded agency. -/
def publicAssociationMissionRoute (competentErection : Bool) (publicAssociationOrConfederation : Bool) (missionNeeded : Bool) : Bool :=
  (competentErection && publicAssociationOrConfederation && missionNeeded)

/-- Sufficient local test: fixing missionNeeded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicAssociationMissionRoute_blocked (competentErection : Bool) (publicAssociationOrConfederation : Bool) :
    publicAssociationMissionRoute competentErection publicAssociationOrConfederation false = false := by
  cases competentErection <;> cases publicAssociationOrConfederation <;> decide

end CanonLaw.BookII.Canon313
