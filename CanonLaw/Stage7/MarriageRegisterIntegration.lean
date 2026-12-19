import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookII.Canon535
import CanonLaw.BookIV.Canon1133

/-! Stage 7 Book II/IV registry exception bridge. Canon 535's baptismal
register update is constrained by the c.1133 secret-marriage route: a secret
marriage is recorded in the special secret register, not treated as a routine
public baptismal-register status entry in this model. -/
namespace CanonLaw.Stage7.MarriageRegisterIntegration

open CanonLaw.Ontology

structure MarriageRegisterCase where
  parish : JuridicPersonId
  canon535StatusSubject : PhysicalPersonId
  canon1133MarriageParty : PhysicalPersonId
  canon535RecordedEvent : EventId
  canon1133MarriageEvent : EventId
  baptismRegisterExists : Bool
  marriageIsSecret : Bool

def OrdinaryStatusRegisterDutyByCanon535 (c : MarriageRegisterCase) : Bool :=
  CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty
    c.baptismRegisterExists (!c.marriageIsSecret)

def SecretMarriageRegisterDutyByCanon1133 (c : MarriageRegisterCase) : Bool :=
  CanonLaw.BookIV.Canon1133.secretRegisterDuty c.marriageIsSecret

/-- The secret-marriage exception directs the same marriage event to the
special secret register and blocks the ordinary status-register route. -/
theorem secret_marriage_uses_only_special_register_route
    (c : MarriageRegisterCase)
    (sameParty : c.canon535StatusSubject = c.canon1133MarriageParty)
    (sameMarriage : c.canon535RecordedEvent = c.canon1133MarriageEvent)
    (register : c.baptismRegisterExists = true)
    (secret : c.marriageIsSecret = true) :
    c.canon535StatusSubject = c.canon1133MarriageParty ∧
      c.canon535RecordedEvent = c.canon1133MarriageEvent ∧
      OrdinaryStatusRegisterDutyByCanon535 c = false ∧
      SecretMarriageRegisterDutyByCanon1133 c = true := by
  exact ⟨sameParty, sameMarriage, by simp [OrdinaryStatusRegisterDutyByCanon535,
    CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty,
    SecretMarriageRegisterDutyByCanon1133,
    CanonLaw.BookIV.Canon1133.secretRegisterDuty, register, secret]⟩

/-- An ordinary non-secret marriage takes the status-register route and does
not activate c.1133's secret register duty. -/
theorem ordinary_marriage_uses_status_register_route
    (c : MarriageRegisterCase)
    (sameParty : c.canon535StatusSubject = c.canon1133MarriageParty)
    (sameMarriage : c.canon535RecordedEvent = c.canon1133MarriageEvent)
    (register : c.baptismRegisterExists = true)
    (notSecret : c.marriageIsSecret = false) :
    c.canon535StatusSubject = c.canon1133MarriageParty ∧
      c.canon535RecordedEvent = c.canon1133MarriageEvent ∧
      OrdinaryStatusRegisterDutyByCanon535 c = true ∧
      SecretMarriageRegisterDutyByCanon1133 c = false := by
  exact ⟨sameParty, sameMarriage, by simp [OrdinaryStatusRegisterDutyByCanon535,
    CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty,
    SecretMarriageRegisterDutyByCanon1133,
    CanonLaw.BookIV.Canon1133.secretRegisterDuty, register, notSecret]⟩

/-- Concrete secret-marriage exception case. -/
theorem secret_marriage_counterexample_to_ordinary_route :
    let c : MarriageRegisterCase := {
      parish := ⟨"parish-3"⟩
      canon535StatusSubject := ⟨"person-in-secret-marriage-1"⟩
      canon1133MarriageParty := ⟨"person-in-secret-marriage-1"⟩
      canon535RecordedEvent := ⟨"secret-marriage-1"⟩
      canon1133MarriageEvent := ⟨"secret-marriage-1"⟩
      baptismRegisterExists := true
      marriageIsSecret := true
    }
    c.canon535StatusSubject = c.canon1133MarriageParty ∧
      c.canon535RecordedEvent = c.canon1133MarriageEvent ∧
      OrdinaryStatusRegisterDutyByCanon535 c = false ∧
      SecretMarriageRegisterDutyByCanon1133 c = true := by
  decide

end CanonLaw.Stage7.MarriageRegisterIntegration
