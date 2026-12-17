import CanonLaw.Stage4.SubjectAndRepresentation
import CanonLaw.Stage4.AscriptionPrescription
import CanonLaw.BookI.Canon1

/-! C.1, local source witness in `data/processed/reconciled-candidate-inventory.json`.
This formalizes the Code's named ecclesial scope, not current applicability of
an individual canon or the Church membership of a particular person. -/
namespace CanonLaw.Stage4.CodeScope

open CanonLaw.Ontology

structure CanonScopeCase where
  canon : CanonId
  subject : SubjectId
  latinChurch : AscriptionPrescription.ChurchId
  church : AscriptionPrescription.ChurchId

def RegardedByCodeByCanon1 (c : CanonScopeCase) : Prop :=
  CanonLaw.BookI.Canon1.concerns c.latinChurch c.church

theorem latin_church_is_within_canon1_scope (c : CanonScopeCase)
    (latin : c.church = c.latinChurch) : RegardedByCodeByCanon1 c := latin

theorem other_church_is_outside_canon1_scope (c : CanonScopeCase)
    (other : c.church ≠ c.latinChurch) :
    ¬ RegardedByCodeByCanon1 c := by
  intro scope
  exact other scope

/-- Personal scope under c.11 and ecclesial scope under c.1 are separate
requirements. C.11's age/membership facts do not infer Latin ascription. -/
def WithinCodeAndPersonalScope (c : CanonScopeCase)
    (personal : SubjectAndRepresentation.EcclesiasticalLawCase) : Prop :=
  RegardedByCodeByCanon1 c ∧
    c.canon = personal.version.provision.canon ∧
    c.subject = .physical personal.person ∧
    SubjectAndRepresentation.Canon11PersonalScope personal

theorem canon11_personal_scope_does_not_override_canon1_other_church
    (c : CanonScopeCase)
    (personal : SubjectAndRepresentation.EcclesiasticalLawCase)
    (other : c.church ≠ c.latinChurch) :
    ¬ WithinCodeAndPersonalScope c personal := by
  intro both
  exact other_church_is_outside_canon1_scope c other both.1

end CanonLaw.Stage4.CodeScope
