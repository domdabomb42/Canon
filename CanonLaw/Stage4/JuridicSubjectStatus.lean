import CanonLaw.Stage4.JuridicPersons

/-! C.113 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. Moral personality by
divine ordinance and the Church's juridic-person classification are distinct
grounds. These declarations do not manufacture rights or obligations. -/
namespace CanonLaw.Stage4.JuridicSubjectStatus

open CanonLaw.Ontology

structure ChurchIdentityModel where
  catholicChurch : JuridicPersonId
  apostolicSee : JuridicPersonId
  distinctIdentities : catholicChurch ≠ apostolicSee
  divineOrdinance : JuridicPersonId → Prop
  churchGround : divineOrdinance catholicChurch
  seeGround : divineOrdinance apostolicSee

inductive MoralPersonByCanon113p1 (m : ChurchIdentityModel) :
    JuridicPersonId → Prop where
  | church : MoralPersonByCanon113p1 m m.catholicChurch
  | see : MoralPersonByCanon113p1 m m.apostolicSee

theorem church_and_see_have_separately_identified_moral_personality
    (m : ChurchIdentityModel) :
    MoralPersonByCanon113p1 m m.catholicChurch ∧
      MoralPersonByCanon113p1 m m.apostolicSee :=
  ⟨.church, .see⟩

theorem c113_moral_personality_requires_identified_ordinance
    (m : ChurchIdentityModel) (p : JuridicPersonId)
    (h : MoralPersonByCanon113p1 m p) : m.divineOrdinance p := by
  cases h with
  | church => exact m.churchGround
  | see => exact m.seeGround

structure ChurchSubjectModel where
  inChurch : JuridicPersonId → Prop
  hasJuridicPersonality : JuridicPersonId → Prop
  subjectOfCanonicalRight : SubjectId → String → Prop
  subjectOfCanonicalObligation : SubjectId → String → Prop
  rightCorrespondsToNature : JuridicPersonId → String → Prop
  obligationCorrespondsToNature : JuridicPersonId → String → Prop

def CanonicalJuridicSubjectByCanon113p2 (m : ChurchSubjectModel)
    (p : JuridicPersonId) : Prop :=
  m.inChurch p ∧ m.hasJuridicPersonality p

def JuridicSubjectRightByCanon113p2 (m : ChurchSubjectModel)
    (p : JuridicPersonId) (right : String) : Prop :=
  CanonicalJuridicSubjectByCanon113p2 m p ∧ m.rightCorrespondsToNature p right ∧
    m.subjectOfCanonicalRight (.juridic p) right

def JuridicSubjectObligationByCanon113p2 (m : ChurchSubjectModel)
    (p : JuridicPersonId) (duty : String) : Prop :=
  CanonicalJuridicSubjectByCanon113p2 m p ∧ m.obligationCorrespondsToNature p duty ∧
    m.subjectOfCanonicalObligation (.juridic p) duty

theorem unrelated_physical_subject_right_does_not_establish_juridic_right
    (m : ChurchSubjectModel) (p : JuridicPersonId) (r : String)
    (noJuridicRight : ¬ m.subjectOfCanonicalRight (.juridic p) r) :
    ¬ JuridicSubjectRightByCanon113p2 m p r := by
  intro h
  exact noJuridicRight h.2.2

end CanonLaw.Stage4.JuridicSubjectStatus
