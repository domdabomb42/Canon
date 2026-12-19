import CanonLaw.Core.Identity
import CanonLaw.Core.Acts
import CanonLaw.BookII.Canon535
import CanonLaw.BookIV.Canon895
import CanonLaw.BookIV.Canon1054

/-! Stage 7 Book IV/II recordkeeping bridge. The confirmation notice and the
baptism-register entry remain separate duties. The bridge shares the person,
confirmation event, and identified baptism parish; register availability is an
explicit target-side premise. No sacramental-validity conclusion is made. -/
namespace CanonLaw.Stage7.ConfirmationRegisterIntegration

open CanonLaw.Ontology

structure ConfirmationRegisterCase where
  confirmedPerson : PhysicalPersonId
  confirmationEvent : EventId
  baptismParish : JurisdictionId
  confirmationRecorded : Bool
  baptismParishIdentified : Bool
  baptismRegisterAvailable : Bool
  deriving Repr

def NoticeForBaptismAnnotationByCanon895 (c : ConfirmationRegisterCase) : Bool :=
  CanonLaw.BookIV.Canon895.confirmationNoticeDuty
    c.confirmationRecorded c.baptismParishIdentified

def BaptismStatusEntryDutyByCanon535 (c : ConfirmationRegisterCase) : Bool :=
  CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty
    c.baptismRegisterAvailable c.confirmationRecorded

/-- When a confirmation notice is due and the identified register is available,
the source notice and target entry duties both hold for that confirmation. -/
theorem notice_and_baptism_register_entry_compose
    (c : ConfirmationRegisterCase)
    (recorded : c.confirmationRecorded = true)
    (parish : c.baptismParishIdentified = true)
    (register : c.baptismRegisterAvailable = true) :
    NoticeForBaptismAnnotationByCanon895 c = true ∧
      BaptismStatusEntryDutyByCanon535 c = true := by
  simp [NoticeForBaptismAnnotationByCanon895,
    CanonLaw.BookIV.Canon895.confirmationNoticeDuty,
    BaptismStatusEntryDutyByCanon535,
    CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty,
    recorded, parish, register]

/-- Notice due by c.895 does not replace the separately modeled register
availability condition for c.535's entry duty. -/
theorem notice_without_available_register_does_not_establish_entry
    (c : ConfirmationRegisterCase)
    (recorded : c.confirmationRecorded = true)
    (parish : c.baptismParishIdentified = true)
    (registerMissing : c.baptismRegisterAvailable = false) :
    NoticeForBaptismAnnotationByCanon895 c = true ∧
      BaptismStatusEntryDutyByCanon535 c = false := by
  simp [NoticeForBaptismAnnotationByCanon895,
    CanonLaw.BookIV.Canon895.confirmationNoticeDuty,
    BaptismStatusEntryDutyByCanon535,
    CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty,
    recorded, parish, registerMissing]

/-- Concrete positive case on one person and confirmation event. -/
theorem confirmation_register_positive_case :
    let c : ConfirmationRegisterCase := {
      confirmedPerson := ⟨"person-confirmed-1"⟩
      confirmationEvent := ⟨"confirmation-event-1"⟩
      baptismParish := ⟨"baptism-parish-1"⟩
      confirmationRecorded := true
      baptismParishIdentified := true
      baptismRegisterAvailable := true
    }
    NoticeForBaptismAnnotationByCanon895 c = true ∧
      BaptismStatusEntryDutyByCanon535 c = true := by
  decide

structure OrdinationRegisterCase where
  ordainedPerson : PhysicalPersonId
  ordinationEvent : EventId
  baptismParish : JurisdictionId
  ordinationConferred : Bool
  baptismParishKnown : Bool
  baptismRegisterAvailable : Bool
  deriving Repr

def NoticeForBaptismAnnotationByCanon1054 (c : OrdinationRegisterCase) : Bool :=
  CanonLaw.BookIV.Canon1054.baptismRegisterNoticeDuty
    c.ordinationConferred c.baptismParishKnown

def OrdinationEntryDutyByCanon535 (c : OrdinationRegisterCase) : Bool :=
  CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty
    c.baptismRegisterAvailable c.ordinationConferred

/-- When notice of an ordination is due and the baptism register is available,
the notice and distinct status-entry duties both hold for one identified case. -/
theorem ordination_notice_and_baptism_register_entry_compose
    (c : OrdinationRegisterCase)
    (ordained : c.ordinationConferred = true)
    (parish : c.baptismParishKnown = true)
    (register : c.baptismRegisterAvailable = true) :
    NoticeForBaptismAnnotationByCanon1054 c = true ∧
      OrdinationEntryDutyByCanon535 c = true := by
  simp [NoticeForBaptismAnnotationByCanon1054,
    CanonLaw.BookIV.Canon1054.baptismRegisterNoticeDuty,
    OrdinationEntryDutyByCanon535,
    CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty,
    ordained, parish, register]

/-- The c.1054 notice does not erase the explicit register-availability input
in c.535's modeled entry duty. -/
theorem ordination_notice_without_register_does_not_establish_entry
    (c : OrdinationRegisterCase)
    (ordained : c.ordinationConferred = true)
    (parish : c.baptismParishKnown = true)
    (registerMissing : c.baptismRegisterAvailable = false) :
    NoticeForBaptismAnnotationByCanon1054 c = true ∧
      OrdinationEntryDutyByCanon535 c = false := by
  simp [NoticeForBaptismAnnotationByCanon1054,
    CanonLaw.BookIV.Canon1054.baptismRegisterNoticeDuty,
    OrdinationEntryDutyByCanon535,
    CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty,
    ordained, parish, registerMissing]

theorem ordination_register_positive_case :
    let c : OrdinationRegisterCase := {
      ordainedPerson := ⟨"person-ordained-1"⟩
      ordinationEvent := ⟨"ordination-event-1"⟩
      baptismParish := ⟨"baptism-parish-2"⟩
      ordinationConferred := true
      baptismParishKnown := true
      baptismRegisterAvailable := true
    }
    NoticeForBaptismAnnotationByCanon1054 c = true ∧
      OrdinationEntryDutyByCanon535 c = true := by
  decide

end CanonLaw.Stage7.ConfirmationRegisterIntegration
