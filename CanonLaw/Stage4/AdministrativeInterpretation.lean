import CanonLaw.Core.Coherence

/-! C.36 §§1–2, c.77 and c.92, local clause witnesses in
`data/processed/reconciled-candidate-inventory.json`. Semantic readings and
factual classifications are supplied by an identified interpretive context.
The Vatican-hosted 1983 AAS OCR edition (PDF page index 36, printed p. 6) includes
the rights-restriction category; the archived Latin HTML omitted words.
The witness selection is retained for provenance, not as a legal choice. -/
namespace CanonLaw.Stage4.AdministrativeInterpretation

open CanonLaw.Ontology

structure CaseId where key : String deriving DecidableEq, Repr

inductive RightsReading where
  | latinAcquiredRights | englishAdditionalRestriction
  deriving DecidableEq

inductive Width where | strict | broad deriving DecidableEq

structure InterpretationCase where
  act : ActId
  matter : CaseId
  words : String
  properMeaning : ActId → String → CaseId → Prop
  commonUsage : ActId → String → CaseId → Prop
  inDoubt : ActId → CaseId → Prop
  concernsLitigation : ActId → Prop
  concernsPenalty : ActId → Prop
  harmsAcquiredRights : ActId → Prop
  restrictsPersonalRights : ActId → Prop
  contraryToBeneficialLaw : ActId → Prop
  expressed : ActId → CaseId → Prop
  selectedRightsReading : RightsReading
  proposedWidth : Option Width

def WordsAllow (c : InterpretationCase) : Prop :=
  c.properMeaning c.act c.words c.matter ∧
  c.commonUsage c.act c.words c.matter

def StrictCategory (c : InterpretationCase) : Prop :=
  c.concernsLitigation c.act ∨ c.concernsPenalty c.act ∨
  c.harmsAcquiredRights c.act ∨ c.contraryToBeneficialLaw c.act ∨
  c.restrictsPersonalRights c.act

inductive WidthByCanon36p1 (c : InterpretationCase) : Width → Prop where
  | strict : c.inDoubt c.act c.matter → StrictCategory c →
      WidthByCanon36p1 c .strict
  | broad : c.inDoubt c.act c.matter → ¬ StrictCategory c →
      WidthByCanon36p1 c .broad

/-- Outside doubt, the ordinary lexical rule applies without selecting a
strict or broad doubtful reading. -/
def OrdinaryReadingByCanon36p1 (c : InterpretationCase) : Prop :=
  ¬ c.inDoubt c.act c.matter ∧ WordsAllow c

def ReadingByCanon36p1 (c : InterpretationCase) : Prop :=
  WordsAllow c ∧
  (¬ c.inDoubt c.act c.matter ∨
    ∃ width, c.proposedWidth = some width ∧ WidthByCanon36p1 c width)

def ApplicationByCanon36p2 (c : InterpretationCase) : Prop :=
  c.expressed c.act c.matter

theorem penal_doubt_uses_strict_reading (c : InterpretationCase)
    (doubt : c.inDoubt c.act c.matter)
    (penal : c.concernsPenalty c.act) :
    WidthByCanon36p1 c .strict :=
  .strict doubt (Or.inr (Or.inl penal))

theorem strict_and_broad_doubt_cannot_both_apply (c : InterpretationCase) :
    ¬ (WidthByCanon36p1 c .strict ∧ WidthByCanon36p1 c .broad) := by
  intro ⟨strict, broad⟩
  cases strict with
  | strict _ category =>
    cases broad with
    | broad _ noCategory => exact noCategory category

theorem restriction_of_personal_rights_requires_strict_width
    (c : InterpretationCase)
    (doubt : c.inDoubt c.act c.matter)
    (restriction : c.restrictsPersonalRights c.act) :
    WidthByCanon36p1 c .strict :=
  .strict doubt (Or.inr (Or.inr (Or.inr (Or.inr restriction))))

theorem broad_proposal_conflicts_with_strict_doubt
    (c : InterpretationCase)
    (doubt : c.inDoubt c.act c.matter)
    (category : StrictCategory c)
    (proposed : c.proposedWidth = some .broad) :
    ¬ ReadingByCanon36p1 c := by
  intro reading
  rcases reading.2 with noDoubt | ⟨width, chosen, allowed⟩
  · exact noDoubt doubt
  · have same := Option.some.inj (chosen.symm.trans proposed)
    rw [same] at allowed
    exact strict_and_broad_doubt_cannot_both_apply c ⟨.strict doubt category, allowed⟩

theorem unexpressed_case_cannot_be_extended (c : InterpretationCase)
    (unexpressed : ¬ c.expressed c.act c.matter) :
    ¬ ApplicationByCanon36p2 c := unexpressed

structure PrivilegeInterpretationCase where
  base : InterpretationCase
  privilege : ActId
  identifiesPrivilege : base.act = privilege
  beneficiaries : List SubjectId
  beneficiariesNonempty : beneficiaries ≠ []
  actualBeneficiary : ActId → SubjectId → Prop
  beneficiaryRosterComplete : ∀ person,
    person ∈ beneficiaries ↔ actualBeneficiary privilege person
  confersRealFavorUnderReading : InterpretationCase → SubjectId → Prop

def PrivilegeReadingByCanon77 (c : PrivilegeInterpretationCase) : Prop :=
  ReadingByCanon36p1 c.base ∧
  ∀ person, person ∈ c.beneficiaries →
    c.confersRealFavorUnderReading c.base person

theorem strict_doubt_without_favor_cannot_interpret_privilege
    (c : PrivilegeInterpretationCase) (person : SubjectId)
    (beneficiary : c.actualBeneficiary c.privilege person)
    (noFavor : ¬ c.confersRealFavorUnderReading c.base person) :
    ¬ PrivilegeReadingByCanon77 c :=
  fun reading => noFavor (reading.2 person ((c.beneficiaryRosterComplete person).2 beneficiary))

structure DispensationInterpretationCase where
  dispensation : InterpretationCase
  isDispensation : ActId → Prop
  identifiedDispensation : isDispensation dispensation.act
  powerGrant : InterpretationCase
  grantsDispensingPower : ActId → Prop
  identifiedDispensingPower : grantsDispensingPower powerGrant.act
  grantForParticularCase : ActId → CaseId → Prop
  identifiedGrant : grantForParticularCase powerGrant.act powerGrant.matter

inductive StrictByCanon92 (c : DispensationInterpretationCase) :
    ActId → CaseId → Prop where
  | dispensation : StrictByCanon92 c c.dispensation.act c.dispensation.matter
  | particularPower : StrictByCanon92 c c.powerGrant.act c.powerGrant.matter

/-- C.92 identifies the strict width. The lexical requirements of c.36 §1
are still required for the proposed interpretation. -/
def ReadingByCanon92 (c : DispensationInterpretationCase)
    (reading : InterpretationCase) : Prop :=
  (reading = c.dispensation ∨ reading = c.powerGrant) ∧
  WordsAllow reading ∧ reading.proposedWidth = some .strict

theorem particular_dispensation_power_is_strict_even_without_doubt
    (c : DispensationInterpretationCase)
    (_noDoubt : ¬ c.powerGrant.inDoubt c.powerGrant.act c.powerGrant.matter) :
    StrictByCanon92 c c.powerGrant.act c.powerGrant.matter :=
  .particularPower

end CanonLaw.Stage4.AdministrativeInterpretation
