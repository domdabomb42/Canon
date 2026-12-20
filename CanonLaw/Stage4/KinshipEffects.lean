import CanonLaw.Core.ValidatedKinship

/-! Local witness: `data/processed/reconciled-candidate-inventory.json`,
cc.108–109. The arithmetic comes from `BookI.Kinship.measure`; parent paths
must first satisfy `ValidatedLine`. These proofs do not authenticate a
genealogy or decide a marriage's validity. -/
namespace CanonLaw.Stage4.KinshipEffects

open CanonLaw.Ontology
open CanonLaw.Ontology.FoundationAdapters
open CanonLaw.BookI.Kinship

structure Genealogy where
  Parent : PhysicalPersonId → PhysicalPersonId → Prop
  irreflexive : ∀ p, ¬ Parent p p
  acyclic : ∀ p path, parentPath Parent p path → p ∉ path

def BloodRelatedAtDegree (g : Genealogy) (p q : PhysicalPersonId)
    (kind : LineKind) (degree : Nat) : Prop :=
  ∃ line : ValidatedLine,
    line.Parent = g.Parent ∧
    ((line.first = p ∧ line.second = q) ∨
      (line.first = q ∧ line.second = p)) ∧
    line.classification = (kind, degree)

theorem canon108_direct_degree_counts_validated_generations
    (line : ValidatedLine) (child : PhysicalPersonId)
    (rest : List PhysicalPersonId)
    (shape : line.line = .direct child rest) :
    line.classification = (.direct, rest.length + 1) := by
  simp [ValidatedLine.classification, kinshipMeasure, shape,
    CanonLaw.BookI.Kinship.measure]

theorem canon108_collateral_degree_counts_both_validated_branches
    (line : ValidatedLine) (left right : PhysicalPersonId)
    (leftRest rightRest : List PhysicalPersonId)
    (shape : line.line = .collateral left leftRest right rightRest) :
    line.classification =
      (.collateral, (leftRest.length + 1) + (rightRest.length + 1)) := by
  simp [ValidatedLine.classification, kinshipMeasure, shape,
    CanonLaw.BookI.Kinship.measure]

theorem validated_blood_relation_has_positive_degree
    (g : Genealogy) (p q : PhysicalPersonId) (kind : LineKind) (degree : Nat)
    (blood : BloodRelatedAtDegree g p q kind degree) : 0 < degree := by
  rcases blood with ⟨line, _, _, classified⟩
  cases shape : line.line with
  | direct child rest =>
    have count := canon108_direct_degree_counts_validated_generations
      line child rest shape
    rw [count] at classified
    cases classified
    exact Nat.zero_lt_succ _
  | collateral left ls right rs =>
    have count := canon108_collateral_degree_counts_both_validated_branches
      line left right ls rs shape
    rw [count] at classified
    cases classified
    exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _)
      (Nat.le_add_right _ _)

theorem validated_blood_relation_is_symmetric
    (g : Genealogy) (p q : PhysicalPersonId) (kind : LineKind) (degree : Nat)
    (blood : BloodRelatedAtDegree g p q kind degree) :
    BloodRelatedAtDegree g q p kind degree := by
  rcases blood with ⟨line, shared, ends, classified⟩
  exact ⟨line, shared, ends.symm, classified⟩

theorem validated_line_enters_shared_genealogy
    (g : Genealogy) (line : ValidatedLine)
    (p q : PhysicalPersonId) (kind : LineKind) (degree : Nat)
    (sameParent : line.Parent = g.Parent)
    (endpoints : line.first = p ∧ line.second = q)
    (classified : line.classification = (kind, degree)) :
    BloodRelatedAtDegree g p q kind degree :=
  ⟨line, sameParent, Or.inl endpoints, classified⟩

/-- The spouse roles are explicit, as in the c.109 local witness. The
marriage's validity is a supplied fact; consummation is not a prerequisite. -/
structure AffinityCase where
  genealogy : Genealogy
  husband : PhysicalPersonId
  wife : PhysicalPersonId
  distinct : husband ≠ wife
  isMan : PhysicalPersonId → Prop
  isWoman : PhysicalPersonId → Prop
  man : isMan husband
  woman : isWoman wife
  validMarriage : PhysicalPersonId → PhysicalPersonId → Prop
  consummated : Prop

inductive AffinityByCanon109 (c : AffinityCase)
    (p relative : PhysicalPersonId) (kind : LineKind)
    (degree : Nat) : Prop where
  | husbandsAffinity : p = c.husband →
      c.validMarriage c.husband c.wife →
      BloodRelatedAtDegree c.genealogy c.wife relative kind degree →
      AffinityByCanon109 c p relative kind degree
  | wifesAffinity : p = c.wife →
      c.validMarriage c.husband c.wife →
      BloodRelatedAtDegree c.genealogy c.husband relative kind degree →
      AffinityByCanon109 c p relative kind degree
  | relationToHusband : relative = c.husband →
      c.validMarriage c.husband c.wife →
      BloodRelatedAtDegree c.genealogy c.wife p kind degree →
      AffinityByCanon109 c p relative kind degree
  | relationToWife : relative = c.wife →
      c.validMarriage c.husband c.wife →
      BloodRelatedAtDegree c.genealogy c.husband p kind degree →
      AffinityByCanon109 c p relative kind degree

theorem canon109_affinity_is_symmetric
    (c : AffinityCase) (p relative : PhysicalPersonId)
    (kind : LineKind) (degree : Nat)
    (affinity : AffinityByCanon109 c p relative kind degree) :
    AffinityByCanon109 c relative p kind degree := by
  cases affinity with
  | husbandsAffinity eq marriage blood => exact .relationToHusband eq marriage blood
  | wifesAffinity eq marriage blood => exact .relationToWife eq marriage blood
  | relationToHusband eq marriage blood => exact .husbandsAffinity eq marriage blood
  | relationToWife eq marriage blood => exact .wifesAffinity eq marriage blood

theorem valid_marriage_transfers_wifes_blood_degree_to_husband
    (c : AffinityCase) (relative : PhysicalPersonId)
    (kind : LineKind) (degree : Nat)
    (marriage : c.validMarriage c.husband c.wife)
    (blood : BloodRelatedAtDegree c.genealogy c.wife relative kind degree) :
    AffinityByCanon109 c c.husband relative kind degree :=
  .husbandsAffinity rfl marriage blood

theorem validated_wifes_line_transfers_its_degree_to_husband
    (c : AffinityCase) (line : ValidatedLine)
    (relative : PhysicalPersonId) (kind : LineKind) (degree : Nat)
    (marriage : c.validMarriage c.husband c.wife)
    (sameParent : line.Parent = c.genealogy.Parent)
    (endpoints : line.first = c.wife ∧ line.second = relative)
    (classified : line.classification = (kind, degree)) :
    AffinityByCanon109 c c.husband relative kind degree := by
  have blood := validated_line_enters_shared_genealogy c.genealogy line
    c.wife relative kind degree sameParent endpoints classified
  exact valid_marriage_transfers_wifes_blood_degree_to_husband
    c relative kind degree marriage blood

theorem valid_marriage_transfers_husbands_blood_degree_to_wife
    (c : AffinityCase) (relative : PhysicalPersonId)
    (kind : LineKind) (degree : Nat)
    (marriage : c.validMarriage c.husband c.wife)
    (blood : BloodRelatedAtDegree c.genealogy c.husband relative kind degree) :
    AffinityByCanon109 c c.wife relative kind degree :=
  .wifesAffinity rfl marriage blood

theorem unconsummated_valid_marriage_keeps_affinity_route
    (c : AffinityCase) (relative : PhysicalPersonId)
    (kind : LineKind) (degree : Nat)
    (marriage : c.validMarriage c.husband c.wife)
    (_unconsummated : ¬ c.consummated)
    (blood : BloodRelatedAtDegree c.genealogy c.wife relative kind degree) :
    AffinityByCanon109 c c.husband relative kind degree :=
  valid_marriage_transfers_wifes_blood_degree_to_husband c relative kind degree marriage blood

theorem no_valid_marriage_no_canon109_affinity
    (c : AffinityCase) (p relative : PhysicalPersonId)
    (kind : LineKind) (degree : Nat)
    (invalid : ¬ c.validMarriage c.husband c.wife) :
    ¬ AffinityByCanon109 c p relative kind degree := by
  intro affinity
  cases affinity with
  | husbandsAffinity _ marriage _ => exact invalid marriage
  | wifesAffinity _ marriage _ => exact invalid marriage
  | relationToHusband _ marriage _ => exact invalid marriage
  | relationToWife _ marriage _ => exact invalid marriage

theorem affinity_preserves_validated_degree
    (c : AffinityCase) (p relative : PhysicalPersonId)
    (kind : LineKind) (degree : Nat)
    (affinity : AffinityByCanon109 c p relative kind degree) :
    0 < degree := by
  cases affinity with
  | husbandsAffinity _ _ blood =>
    exact validated_blood_relation_has_positive_degree _ _ _ _ _ blood
  | wifesAffinity _ _ blood =>
    exact validated_blood_relation_has_positive_degree _ _ _ _ _ blood
  | relationToHusband _ _ blood =>
    exact validated_blood_relation_has_positive_degree _ _ _ _ _ blood
  | relationToWife _ _ blood =>
    exact validated_blood_relation_has_positive_degree _ _ _ _ _ blood

end CanonLaw.Stage4.KinshipEffects
