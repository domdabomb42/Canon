import CanonLaw.Stage4.AdministrativeActs
import CanonLaw.Stage4.TimeComputation

/-! C.76 §§1–2, local witness in
`data/processed/reconciled-candidate-inventory.json`. A grant through an
identified particular act and a presumption from possession are distinct.
The latter establishes no objective historical grant without further proof. -/
namespace CanonLaw.Stage4.PrivilegeGrantAndPossession

open CanonLaw.Ontology
open CanonLaw.Stage4.AdministrativeActs

structure PrivilegeGrantCase where
  act : SingularAct
  particularAct : ActId → Prop
  isFavor : ActId → Prop
  benefits : ActId → SubjectId → Prop
  beneficiaries : List SubjectId
  beneficiariesDistinct : beneficiaries.Nodup
  primaryIncluded : act.beneficiary ∈ beneficiaries
  identifiedBenefits : ∀ person, person ∈ beneficiaries ↔ benefits act.identity person
  legislator : SubjectId → Prop
  legislatorCompetentFor : SubjectId → ActId → Instant → Prop
  executivePower : SubjectId → Instant → Prop
  legislatorGrantedPrivilegePower : SubjectId → SubjectId → Prop
  delegatedPrivilegeScope : SubjectId → SubjectId → ActId → Instant → Prop

def Canon76PrivilegeContent (c : PrivilegeGrantCase) : Prop :=
  c.particularAct c.act.identity ∧ c.isFavor c.act.identity ∧
    (∀ person, person ∈ c.beneficiaries ↔ c.benefits c.act.identity person)

inductive AuthorizedPrivilegeGrantByCanon76p1
    (c : PrivilegeGrantCase) : Prop where
  | legislator :
      Canon76PrivilegeContent c →
      c.legislator c.act.issuer →
      c.legislatorCompetentFor c.act.issuer c.act.identity c.act.issuedAt →
      AuthorizedPrivilegeGrantByCanon76p1 c
  | delegatedExecutive (lawgiver : SubjectId) :
      Canon76PrivilegeContent c →
      c.legislator lawgiver →
      c.legislatorCompetentFor lawgiver c.act.identity c.act.issuedAt →
      c.executivePower c.act.issuer c.act.issuedAt →
      c.legislatorGrantedPrivilegePower lawgiver c.act.issuer →
      c.delegatedPrivilegeScope lawgiver c.act.issuer c.act.identity c.act.issuedAt →
      AuthorizedPrivilegeGrantByCanon76p1 c

theorem legislator_can_grant_identified_particular_favor
    (c : PrivilegeGrantCase)
    (particular : c.particularAct c.act.identity)
    (favor : c.isFavor c.act.identity)
    (legislator : c.legislator c.act.issuer)
    (competent : c.legislatorCompetentFor c.act.issuer c.act.identity c.act.issuedAt) :
    AuthorizedPrivilegeGrantByCanon76p1 c :=
  .legislator ⟨particular, favor, c.identifiedBenefits⟩ legislator competent

theorem executive_power_alone_does_not_supply_privilege_grant_route
    (c : PrivilegeGrantCase)
    (notLegislator : ¬ c.legislator c.act.issuer)
    (noLegislatorGrant : ∀ lawgiver,
      ¬ c.legislatorGrantedPrivilegePower lawgiver c.act.issuer) :
    ¬ AuthorizedPrivilegeGrantByCanon76p1 c := by
  intro route
  cases route with
  | legislator _ issuerLawgiver _ => exact notLegislator issuerLawgiver
  | delegatedExecutive lawgiver _ _ _ _ grant _ =>
      exact noLegislatorGrant lawgiver grant

structure PrivilegePossessionCase where
  privilegeClaim : String
  possessor : SubjectId
  beginning : Instant
  assessment : Instant
  ordered : beginning.tick ≤ assessment.tick
  calendar : TimeComputation.CalendarCorrespondence
  dateAt : Instant → CalendarDate
  dateMonotone : ∀ a b, a.tick ≤ b.tick →
    calendar.ordinalDay (dateAt a) ≤ calendar.ordinalDay (dateAt b)
  centuryAdvance : ∀ date,
    calendar.ordinalDay date < calendar.ordinalDay
      (TimeComputation.defaultFinalEndpoint calendar.model date (.years 100)).date
  possessesAt : SubjectId → String → Instant → Prop
  continuousPossession : ∀ t,
    beginning.tick ≤ t.tick → t.tick ≤ assessment.tick →
      possessesAt possessor privilegeClaim t
  immemorialPossessionEstablished : SubjectId → String → Instant → Prop

def CentenaryPossession (c : PrivilegePossessionCase) : Prop :=
  c.calendar.ordinalDay
      (TimeComputation.defaultFinalEndpoint c.calendar.model
        (c.dateAt c.beginning) (.years 100)).date ≤
    c.calendar.ordinalDay (c.dateAt c.assessment)

inductive PresumedPrivilegeGrantByCanon76p2
    (c : PrivilegePossessionCase) : Prop where
  | centenary : CentenaryPossession c →
      PresumedPrivilegeGrantByCanon76p2 c
  | immemorial :
      c.immemorialPossessionEstablished c.possessor
        c.privilegeClaim c.assessment →
      PresumedPrivilegeGrantByCanon76p2 c

theorem century_of_continuous_possession_induces_presumption
    (c : PrivilegePossessionCase)
    (elapsed : CentenaryPossession c) :
    PresumedPrivilegeGrantByCanon76p2 c :=
  .centenary elapsed

theorem centenary_requires_later_calendar_date
    (c : PrivilegePossessionCase) (elapsed : CentenaryPossession c) :
    c.calendar.ordinalDay (c.dateAt c.beginning) <
      c.calendar.ordinalDay (c.dateAt c.assessment) :=
  Nat.lt_of_lt_of_le (c.centuryAdvance (c.dateAt c.beginning)) elapsed

theorem established_immemorial_possession_induces_presumption
    (c : PrivilegePossessionCase)
    (immemorial : c.immemorialPossessionEstablished
      c.possessor c.privilegeClaim c.assessment) :
    PresumedPrivilegeGrantByCanon76p2 c :=
  .immemorial immemorial

theorem shorter_possession_without_immemorial_finding_no_presumption
    (c : PrivilegePossessionCase)
    (short : ¬ CentenaryPossession c)
    (notImmemorial : ¬ c.immemorialPossessionEstablished
      c.possessor c.privilegeClaim c.assessment) :
    ¬ PresumedPrivilegeGrantByCanon76p2 c := by
  intro presumed
  cases presumed with
  | centenary century => exact short century
  | immemorial established => exact notImmemorial established

end CanonLaw.Stage4.PrivilegeGrantAndPossession
