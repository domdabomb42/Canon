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
  marriage : EventId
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
    (register : c.baptismRegisterExists = true)
    (secret : c.marriageIsSecret = true) :
    OrdinaryStatusRegisterDutyByCanon535 c = false ∧
      SecretMarriageRegisterDutyByCanon1133 c = true := by
  simp [OrdinaryStatusRegisterDutyByCanon535,
    CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty,
    SecretMarriageRegisterDutyByCanon1133,
    CanonLaw.BookIV.Canon1133.secretRegisterDuty, register, secret]

/-- An ordinary non-secret marriage takes the status-register route and does
not activate c.1133's secret register duty. -/
theorem ordinary_marriage_uses_status_register_route
    (c : MarriageRegisterCase)
    (register : c.baptismRegisterExists = true)
    (notSecret : c.marriageIsSecret = false) :
    OrdinaryStatusRegisterDutyByCanon535 c = true ∧
      SecretMarriageRegisterDutyByCanon1133 c = false := by
  simp [OrdinaryStatusRegisterDutyByCanon535,
    CanonLaw.BookII.Canon535.baptismRecordOtherStatusDuty,
    SecretMarriageRegisterDutyByCanon1133,
    CanonLaw.BookIV.Canon1133.secretRegisterDuty, register, notSecret]

/-- Concrete secret-marriage exception case. -/
theorem secret_marriage_counterexample_to_ordinary_route :
    let c : MarriageRegisterCase := {
      parish := ⟨"parish-3"⟩
      marriage := ⟨"secret-marriage-1"⟩
      baptismRegisterExists := true
      marriageIsSecret := true
    }
    OrdinaryStatusRegisterDutyByCanon535 c = false ∧
      SecretMarriageRegisterDutyByCanon1133 c = true := by
  decide

end CanonLaw.Stage7.MarriageRegisterIntegration
