import CanonLaw.Stage4.ReasonAdapters

/-! Draft witness-scoped fragments of CIC 98 §§1–2. These are local rule
consequences under explicit supplied premises, not a certified legal judgment
engine. No rule here decides applicable law, actual capacity or act validity. -/
namespace CanonLaw.Stage4.Pilot98
open CanonLaw.Ontology

structure RightId where
  key : String
  deriving DecidableEq
structure MatterId where
  key : String
  deriving DecidableEq

/-- A scoped source-specific domain interpretation. Relations for rights and
    legally recognized authority must be established independently. -/
structure RightsCase where
  reasonCase : Pilot99.ReasonCase
  holdsRight : PhysicalPersonId → RightId → Instant → Prop
  concernsRight : RightId → MatterId → Prop
  recognizedParent : PhysicalPersonId → PhysicalPersonId → MatterId → Instant → Prop
  recognizedGuardian : PhysicalPersonId → PhysicalPersonId → MatterId → Instant → Prop
  divineExemption : PhysicalPersonId → MatterId → Instant → Prop
  canonicalExemption : PhysicalPersonId → MatterId → Instant → Prop

def generalFullExerciseRule (c : RightsCase) (p : PhysicalPersonId) : Prop :=
  Pilot97.majorAge c.reasonCase.ageCase p

/-- A claim under the general age rule for an independently held right;
    does not assert effective exercise despite special legal restrictions. -/
inductive GeneralExercise (c : RightsCase) (p : PhysicalPersonId) (r : RightId) : Prop where
  | byMajority : generalFullExerciseRule c p →
      c.holdsRight p r c.reasonCase.ageCase.instant → GeneralExercise c p r

def exemption (c : RightsCase) (p : PhysicalPersonId) (m : MatterId) : Prop :=
  c.divineExemption p m c.reasonCase.ageCase.instant ∨
  c.canonicalExemption p m c.reasonCase.ageCase.instant

def recognizedAuthority (c : RightsCase) (p g : PhysicalPersonId) (m : MatterId) : Prop :=
  c.recognizedParent p g m c.reasonCase.ageCase.instant ∨
  c.recognizedGuardian p g m c.reasonCase.ageCase.instant

inductive MinorAuthority (c : RightsCase) (p g : PhysicalPersonId) (r : RightId)
    (m : MatterId) : Prop where
  | byDefault : Pilot97.minorAge c.reasonCase.ageCase p →
      c.holdsRight p r c.reasonCase.ageCase.instant → c.concernsRight r m →
      recognizedAuthority c p g m → ¬ exemption c p m → MinorAuthority c p g r m

/-- The negative premise is a proof of non-exemption in this interpretation,
    not failure to find evidence of an exemption. -/
theorem canon98_major_own_right (c : RightsCase) (p : PhysicalPersonId) (r : RightId)
    (hAge : Pilot97.majorAge c.reasonCase.ageCase p)
    (hRight : c.holdsRight p r c.reasonCase.ageCase.instant) : GeneralExercise c p r :=
  GeneralExercise.byMajority hAge hRight

theorem canon98_minor_authority (c : RightsCase) (p g : PhysicalPersonId)
    (r : RightId) (m : MatterId) (hAge : Pilot97.minorAge c.reasonCase.ageCase p)
    (hRight : c.holdsRight p r c.reasonCase.ageCase.instant) (hMatter : c.concernsRight r m)
    (hAuthority : recognizedAuthority c p g m) (hNoExemption : ¬ exemption c p m) :
    MinorAuthority c p g r m :=
  MinorAuthority.byDefault hAge hRight hMatter hAuthority hNoExemption

theorem exemption_blocks_default (c : RightsCase) (p g : PhysicalPersonId)
    (r : RightId) (m : MatterId) (h : exemption c p m) : ¬ MinorAuthority c p g r m := by
  intro a
  cases a with
  | byDefault _ _ _ _ noEx => exact noEx h

theorem divine_exemption_blocks (c : RightsCase) (p g : PhysicalPersonId)
    (r : RightId) (m : MatterId) (h : c.divineExemption p m c.reasonCase.ageCase.instant) :
    ¬ MinorAuthority c p g r m := exemption_blocks_default c p g r m (Or.inl h)

theorem canonical_exemption_blocks (c : RightsCase) (p g : PhysicalPersonId)
    (r : RightId) (m : MatterId) (h : c.canonicalExemption p m c.reasonCase.ageCase.instant) :
    ¬ MinorAuthority c p g r m := exemption_blocks_default c p g r m (Or.inr h)

theorem no_right_no_general_exercise (c : RightsCase) (p : PhysicalPersonId) (r : RightId)
    (h : ¬ c.holdsRight p r c.reasonCase.ageCase.instant) : ¬ GeneralExercise c p r := by
  intro a
  cases a with
  | byMajority _ held => exact h held

theorem major_and_minor_routes_disjoint (c : RightsCase) (p g : PhysicalPersonId)
    (r s : RightId) (m : MatterId) : ¬ (GeneralExercise c p r ∧ MinorAuthority c p g s m) := by
  intro h
  rcases h with ⟨general, authority⟩
  cases general with
  | byMajority major _ =>
    cases authority with
    | byDefault minor _ _ _ _ =>
      exact Pilot97.major_minor_disjoint c.reasonCase.ageCase p ⟨major, minor⟩

/-- A general age-based claim can coexist with a c.99 deemed status.
    No conclusion about exercise in a particular act is drawn. -/
theorem majority_rule_with_assimilation (c : RightsCase) (p : PhysicalPersonId)
    (r : RightId) (hAge : Pilot97.majorAge c.reasonCase.ageCase p)
    (hRight : c.holdsRight p r c.reasonCase.ageCase.instant)
    (hLack : Pilot99.establishedHabitualLackOfReason c.reasonCase p) :
    GeneralExercise c p r ∧ Pilot99.legallyAssimilatedToInfant c.reasonCase p :=
  ⟨canon98_major_own_right c p r hAge hRight, (Pilot99.canon99_two_effects c.reasonCase p hLack).2⟩

inductive GuardianTopic where
  | appointment | authority
  deriving DecidableEq

/-- The civil prescripts and canonical override are scoped by topic,
    matter, jurisdiction, subject and the shared case instant. The duty
    bearer and exact applicable external legal provisions are not inferred. -/
structure CivilCase where
  rights : RightsCase
  relevantMatter : PhysicalPersonId → MatterId → GuardianTopic → Prop
  civilJurisdiction : PhysicalPersonId → MatterId → JurisdictionId → Prop
  canonicalOtherwise : PhysicalPersonId → MatterId → JurisdictionId → GuardianTopic → Prop
  diocesanOffice : OfficeId → JurisdictionId → Prop
  bishopCompetence : PhysicalPersonId → PhysicalPersonId → MatterId → JurisdictionId → Instant → Prop
  particularCase : PhysicalPersonId → MatterId → JurisdictionId → Prop
  justCause : PhysicalPersonId → PhysicalPersonId → MatterId → JurisdictionId → Instant → Prop
  decisionContent : ActId → PhysicalPersonId → PhysicalPersonId → PhysicalPersonId → MatterId → JurisdictionId → Prop
  decisionStillApplicable : ActId → PhysicalPersonId → MatterId → JurisdictionId → Instant → Prop

/-- Establish a decision to provide another guardian, not appointment validity.
    Officeholding, office type, jurisdiction-specific competence, just cause,
    and event/act facts are distinct supplied premises. -/
structure BishopDecision (c : CivilCase) (p : PhysicalPersonId) (m : MatterId)
    (j : JurisdictionId) where
  bishop : PhysicalPersonId
  otherGuardian : PhysicalPersonId
  office : OfficeId
  act : Act
  event : Event
  heldOffice : c.rights.reasonCase.ageCase.model.facts.officeHeld bishop office event.occurredAt
  officeKind : c.diocesanOffice office j
  competent : c.bishopCompetence bishop p m j event.occurredAt
  particular : c.particularCase p m j
  cause : c.justCause bishop p m j event.occurredAt
  coherentAct : actCoherent c.rights.reasonCase.ageCase.model act
  coherentEvent : eventCoherent c.rights.reasonCase.ageCase.model event
  actEvent : act.event = event.id
  byAssessment : event.occurredAt.tick ≤ c.rights.reasonCase.ageCase.instant.tick
  stillApplicable : c.decisionStillApplicable act.id p m j c.rights.reasonCase.ageCase.instant
  actor : c.rights.reasonCase.ageCase.model.facts.participant act.id (.physical bishop) .actor
  content : c.decisionContent act.id bishop p otherGuardian m j

/-- Appointment-specific exception trigger; extending the exception to
    guardian powers is deliberately deferred. -/
def bishopAppointmentException (c : CivilCase) (p : PhysicalPersonId) (m : MatterId)
    (j : JurisdictionId) : Prop := Nonempty (BishopDecision c p m j)

/-- Default reception of civil prescripts for the appointment topic only.
    This is a scoped local requirement, not an assigned duty on a named actor. -/
inductive CivilAppointmentRequirement (c : CivilCase) (p : PhysicalPersonId)
    (m : MatterId) (j : JurisdictionId) : Prop where
  | byDefault : c.relevantMatter p m .appointment → c.civilJurisdiction p m j →
      ¬ c.canonicalOtherwise p m j .appointment → ¬ bishopAppointmentException c p m j →
      CivilAppointmentRequirement c p m j

/-- Positive base for the civil guardian-authority rule, before resolving
    exceptions (especially the scope of the bishop decision). -/
def civilAuthorityBase (c : CivilCase) (p : PhysicalPersonId) (m : MatterId)
    (j : JurisdictionId) : Prop := c.relevantMatter p m .authority ∧ c.civilJurisdiction p m j

/-- C.98 §2 refers both guardian appointment and guardian authority to civil
law. The bishop's exceptional appointment of another guardian does not by
itself displace civil rules governing that guardian's authority. -/
inductive CivilAuthorityRequirement (c : CivilCase) (p : PhysicalPersonId)
    (m : MatterId) (j : JurisdictionId) : Prop where
  | byDefault : civilAuthorityBase c p m j →
      ¬ c.canonicalOtherwise p m j .authority →
      CivilAuthorityRequirement c p m j

theorem civil_guardian_authority_default (c : CivilCase)
    (p : PhysicalPersonId) (m : MatterId) (j : JurisdictionId)
    (relevant : c.relevantMatter p m .authority)
    (jurisdiction : c.civilJurisdiction p m j)
    (noOverride : ¬ c.canonicalOtherwise p m j .authority) :
    CivilAuthorityRequirement c p m j :=
  .byDefault ⟨relevant, jurisdiction⟩ noOverride

theorem bishop_appointment_exception_does_not_cancel_civil_authority_rule
    (c : CivilCase) (p : PhysicalPersonId) (m : MatterId)
    (j : JurisdictionId) (_decision : BishopDecision c p m j)
    (relevant : c.relevantMatter p m .authority)
    (jurisdiction : c.civilJurisdiction p m j)
    (noOverride : ¬ c.canonicalOtherwise p m j .authority) :
    CivilAuthorityRequirement c p m j :=
  civil_guardian_authority_default c p m j relevant jurisdiction noOverride

theorem authority_specific_canonical_override_blocks_civil_default
    (c : CivilCase) (p : PhysicalPersonId) (m : MatterId)
    (j : JurisdictionId)
    (override : c.canonicalOtherwise p m j .authority) :
    ¬ CivilAuthorityRequirement c p m j := by
  intro requirement
  cases requirement with
  | byDefault _ noOverride => exact noOverride override

theorem bishop_decision_triggers_exception (c : CivilCase) (p : PhysicalPersonId)
    (m : MatterId) (j : JurisdictionId) (d : BishopDecision c p m j) :
    bishopAppointmentException c p m j := ⟨d⟩

theorem bishop_exception_blocks_appointment_default (c : CivilCase) (p : PhysicalPersonId)
    (m : MatterId) (j : JurisdictionId) (d : BishopDecision c p m j) :
    ¬ CivilAppointmentRequirement c p m j := by
  intro h
  cases h with
  | byDefault _ _ _ noBishop => exact noBishop ⟨d⟩

theorem canonical_override_blocks_appointment_default (c : CivilCase) (p : PhysicalPersonId)
    (m : MatterId) (j : JurisdictionId) (override : c.canonicalOtherwise p m j .appointment) :
    ¬ CivilAppointmentRequirement c p m j := by
  intro h
  cases h with
  | byDefault _ _ noOverride _ => exact noOverride override

theorem civil_appointment_default (c : CivilCase) (p : PhysicalPersonId)
    (m : MatterId) (j : JurisdictionId) (matter : c.relevantMatter p m .appointment)
    (jurisdiction : c.civilJurisdiction p m j)
    (noOverride : ¬ c.canonicalOtherwise p m j .appointment)
    (noBishop : ¬ bishopAppointmentException c p m j) : CivilAppointmentRequirement c p m j :=
  CivilAppointmentRequirement.byDefault matter jurisdiction noOverride noBishop

end CanonLaw.Stage4.Pilot98
