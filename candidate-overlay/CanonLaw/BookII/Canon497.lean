import Std

namespace CanonLaw.BookII.Canon497

/- Canon 497: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 3: appointed membership route; approximate elected half not exact threshold. -/
def bishopAppointedMemberRoute (presbyteralCouncilMember : Bool) (bishopAppointed : Bool) : Bool :=
  (presbyteralCouncilMember && bishopAppointed)

/-- Sufficient local test: fixing bishopAppointed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopAppointedMemberRoute_blocked (presbyteralCouncilMember : Bool) :
    bishopAppointedMemberRoute presbyteralCouncilMember false = false := by
  cases presbyteralCouncilMember <;> decide

/-- [maini1] Approximately half freely elected by priests; no exact fraction inferred. -/
def presbyteralCouncilElectedComponent (presbyteralCouncil : Bool) (freeElectionAccordingToLawStatutes : Bool) : Bool :=
  (presbyteralCouncil && freeElectionAccordingToLawStatutes)

/-- Sufficient local test: fixing freeElectionAccordingToLawStatutes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presbyteralCouncilElectedComponent_blocked (presbyteralCouncil : Bool) :
    presbyteralCouncilElectedComponent presbyteralCouncil false = false := by
  cases presbyteralCouncil <;> decide

/-- [maini2] Statutory ex officio membership. -/
def presbyteralCouncilExOfficioComponent (priest : Bool) (officeSpecifiedByStatutes : Bool) : Bool :=
  (priest && officeSpecifiedByStatutes)

/-- Sufficient local test: fixing officeSpecifiedByStatutes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presbyteralCouncilExOfficioComponent_blocked (priest : Bool) :
    presbyteralCouncilExOfficioComponent priest false = false := by
  cases priest <;> decide

end CanonLaw.BookII.Canon497
