import Std

namespace CanonLaw.BookIII.Canon783

/- Canon 783: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann781-792_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

structure MissionaryDutyFacts where
  consecratedInstituteMember : Bool
  dedicatedToChurchServiceByConsecration : Bool
  missionaryActionUndertaken : Bool
  actionFollowsInstituteSpecificManner : Bool
  deriving DecidableEq, Repr

/-- Compliance with c. 783 for an in-scope member; the duty is conditioned on
    consecrated membership and requires the institute-specific manner. -/
def specialMissionaryDuty (f : MissionaryDutyFacts) : Bool :=
  !f.consecratedInstituteMember ||
    (f.dedicatedToChurchServiceByConsecration && f.missionaryActionUndertaken &&
      f.actionFollowsInstituteSpecificManner)

theorem c783_member_requires_missionary_action_in_institute_specific_manner
    (f : MissionaryDutyFacts)
    (h : specialMissionaryDuty f = true)
    (member : f.consecratedInstituteMember = true) :
    f.dedicatedToChurchServiceByConsecration = true /\
      f.missionaryActionUndertaken = true /\ f.actionFollowsInstituteSpecificManner = true := by
  simp [specialMissionaryDuty, member] at h
  rcases h with ⟨dedicatedAndAction, followsManner⟩
  exact ⟨dedicatedAndAction.1, dedicatedAndAction.2, followsManner⟩

end CanonLaw.BookIII.Canon783
