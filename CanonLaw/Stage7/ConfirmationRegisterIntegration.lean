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
  canon895Subject : PhysicalPersonId
  canon535RecordedSubject : PhysicalPersonId
  canon895ConfirmationEvent : EventId
  canon535RecordedEvent : EventId
  canon895BaptismParish : JurisdictionId
  canon535RegisterParish : JurisdictionId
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
    (samePerson : c.canon895Subject = c.canon535RecordedSubject)
    (sameEvent : c.canon895ConfirmationEvent = c.canon535RecordedEvent)
    (sameParish : c.canon895BaptismParish = c.canon535RegisterParish)
    (recorded : c.confirmationRecorded = true)
    (parish : c.baptismParishIdentified = true)
    (register : c.baptismRegisterAvailable = true) :
    c.canon895Subject = c.canon535RecordedSubject ∧
      c.canon895ConfirmationEvent = c.canon535RecordedEvent ∧
      c.canon895BaptismParish = c.canon535RegisterParish ∧
      NoticeForBaptismAnnotationByCanon895 c = true ∧
      BaptismStatusEntryDutyByCanon535 c = true := by
  exact ⟨samePerson, sameEvent, sameParish, by simp [NoticeForBaptismAnnotationByCanon895,
    CanonLaw.BookIV.Canon895.confirmationNoticeDuty,
    BaptismStatusEntryDutyByCanon535,
    CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty,
    recorded, parish, register]⟩

/-- Notice due by c.895 does not replace the separately modeled register
availability condition for c.535's entry duty. -/
theorem notice_without_available_register_does_not_establish_entry
    (c : ConfirmationRegisterCase)
    (samePerson : c.canon895Subject = c.canon535RecordedSubject)
    (sameEvent : c.canon895ConfirmationEvent = c.canon535RecordedEvent)
    (sameParish : c.canon895BaptismParish = c.canon535RegisterParish)
    (recorded : c.confirmationRecorded = true)
    (parish : c.baptismParishIdentified = true)
    (registerMissing : c.baptismRegisterAvailable = false) :
    c.canon895Subject = c.canon535RecordedSubject ∧
      c.canon895ConfirmationEvent = c.canon535RecordedEvent ∧
      c.canon895BaptismParish = c.canon535RegisterParish ∧
      NoticeForBaptismAnnotationByCanon895 c = true ∧
      BaptismStatusEntryDutyByCanon535 c = false := by
  exact ⟨samePerson, sameEvent, sameParish, by simp [NoticeForBaptismAnnotationByCanon895,
    CanonLaw.BookIV.Canon895.confirmationNoticeDuty,
    BaptismStatusEntryDutyByCanon535,
    CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty,
    recorded, parish, registerMissing]⟩

/-- Concrete positive case on one person and confirmation event. -/
theorem confirmation_register_positive_case :
    let c : ConfirmationRegisterCase := {
      canon895Subject := ⟨"person-confirmed-1"⟩
      canon535RecordedSubject := ⟨"person-confirmed-1"⟩
      canon895ConfirmationEvent := ⟨"confirmation-event-1"⟩
      canon535RecordedEvent := ⟨"confirmation-event-1"⟩
      canon895BaptismParish := ⟨"baptism-parish-1"⟩
      canon535RegisterParish := ⟨"baptism-parish-1"⟩
      confirmationRecorded := true
      baptismParishIdentified := true
      baptismRegisterAvailable := true
    }
    c.canon895Subject = c.canon535RecordedSubject ∧
      c.canon895ConfirmationEvent = c.canon535RecordedEvent ∧
      c.canon895BaptismParish = c.canon535RegisterParish ∧
      NoticeForBaptismAnnotationByCanon895 c = true ∧
      BaptismStatusEntryDutyByCanon535 c = true := by
  decide

structure OrdinationRegisterCase where
  canon1054Subject : PhysicalPersonId
  canon535RecordedSubject : PhysicalPersonId
  canon1054OrdinationEvent : EventId
  canon535RecordedEvent : EventId
  canon1054BaptismParish : JurisdictionId
  canon535RegisterParish : JurisdictionId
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
    (samePerson : c.canon1054Subject = c.canon535RecordedSubject)
    (sameEvent : c.canon1054OrdinationEvent = c.canon535RecordedEvent)
    (sameParish : c.canon1054BaptismParish = c.canon535RegisterParish)
    (ordained : c.ordinationConferred = true)
    (parish : c.baptismParishKnown = true)
    (register : c.baptismRegisterAvailable = true) :
    c.canon1054Subject = c.canon535RecordedSubject ∧
      c.canon1054OrdinationEvent = c.canon535RecordedEvent ∧
      c.canon1054BaptismParish = c.canon535RegisterParish ∧
      NoticeForBaptismAnnotationByCanon1054 c = true ∧
      OrdinationEntryDutyByCanon535 c = true := by
  exact ⟨samePerson, sameEvent, sameParish, by simp [NoticeForBaptismAnnotationByCanon1054,
    CanonLaw.BookIV.Canon1054.baptismRegisterNoticeDuty,
    OrdinationEntryDutyByCanon535,
    CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty,
    ordained, parish, register]⟩

/-- The c.1054 notice does not erase the explicit register-availability input
in c.535's modeled entry duty. -/
theorem ordination_notice_without_register_does_not_establish_entry
    (c : OrdinationRegisterCase)
    (samePerson : c.canon1054Subject = c.canon535RecordedSubject)
    (sameEvent : c.canon1054OrdinationEvent = c.canon535RecordedEvent)
    (sameParish : c.canon1054BaptismParish = c.canon535RegisterParish)
    (ordained : c.ordinationConferred = true)
    (parish : c.baptismParishKnown = true)
    (registerMissing : c.baptismRegisterAvailable = false) :
    c.canon1054Subject = c.canon535RecordedSubject ∧
      c.canon1054OrdinationEvent = c.canon535RecordedEvent ∧
      c.canon1054BaptismParish = c.canon535RegisterParish ∧
      NoticeForBaptismAnnotationByCanon1054 c = true ∧
      OrdinationEntryDutyByCanon535 c = false := by
  exact ⟨samePerson, sameEvent, sameParish, by simp [NoticeForBaptismAnnotationByCanon1054,
    CanonLaw.BookIV.Canon1054.baptismRegisterNoticeDuty,
    OrdinationEntryDutyByCanon535,
    CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty,
    ordained, parish, registerMissing]⟩

theorem ordination_register_positive_case :
    let c : OrdinationRegisterCase := {
      canon1054Subject := ⟨"person-ordained-1"⟩
      canon535RecordedSubject := ⟨"person-ordained-1"⟩
      canon1054OrdinationEvent := ⟨"ordination-event-1"⟩
      canon535RecordedEvent := ⟨"ordination-event-1"⟩
      canon1054BaptismParish := ⟨"baptism-parish-2"⟩
      canon535RegisterParish := ⟨"baptism-parish-2"⟩
      ordinationConferred := true
      baptismParishKnown := true
      baptismRegisterAvailable := true
    }
    c.canon1054Subject = c.canon535RecordedSubject ∧
      c.canon1054OrdinationEvent = c.canon535RecordedEvent ∧
      c.canon1054BaptismParish = c.canon535RegisterParish ∧
      NoticeForBaptismAnnotationByCanon1054 c = true ∧
      OrdinationEntryDutyByCanon535 c = true := by
  decide

end CanonLaw.Stage7.ConfirmationRegisterIntegration
