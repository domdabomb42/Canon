import CanonLaw.Core.FoundationAdapters
import CanonLaw.BookIV.Canon1078

namespace CanonLaw.Ontology

open CanonLaw.Ontology.FoundationAdapters

/-- A supplied parent relation validates each edge of a nonempty path. -/
def parentPath (Parent : PhysicalPersonId → PhysicalPersonId → Prop)
    (ancestor : PhysicalPersonId) : List PhysicalPersonId → Prop
  | [] => False
  | [child] => Parent ancestor child
  | child :: rest => Parent ancestor child ∧ parentPath Parent child rest

theorem parentPath_first (Parent : PhysicalPersonId → PhysicalPersonId → Prop)
    (ancestor child : PhysicalPersonId) (rest : List PhysicalPersonId)
    (h : parentPath Parent ancestor (child :: rest)) : Parent ancestor child := by
  cases rest with
  | nil => exact h
  | cons next tail => exact h.1

def pathEnd (first : PhysicalPersonId) : List PhysicalPersonId → PhysicalPersonId
  | [] => first
  | x :: xs => pathEnd x xs

/-- The root witnesses common ancestry. Collateral endpoints must differ. -/
structure ValidatedLine where
  Parent : PhysicalPersonId → PhysicalPersonId → Prop
  parent_irreflexive : ∀ p, ¬ Parent p p
  parent_acyclic : ∀ p path, parentPath Parent p path → p ∉ path
  root : PhysicalPersonId
  first : PhysicalPersonId
  second : PhysicalPersonId
  line : CanonLaw.BookI.Kinship.Line PhysicalPersonId
  valid : match line with
    | .direct child rest =>
        first = root ∧ second = pathEnd child rest ∧
          parentPath Parent root (child :: rest) ∧
          (root :: child :: rest).Nodup
    | .collateral left leftRest right rightRest =>
        first = pathEnd left leftRest ∧ second = pathEnd right rightRest ∧
          first ≠ second ∧ parentPath Parent root (left :: leftRest) ∧
          parentPath Parent root (right :: rightRest) ∧
          (root :: left :: leftRest).Nodup ∧
          (root :: right :: rightRest).Nodup ∧
          (∀ p, p ∈ left :: leftRest → p ∉ right :: rightRest)

def ValidatedLine.classification (v : ValidatedLine) :
    CanonLaw.BookI.Kinship.LineKind × Nat := kinshipMeasure v.line

theorem validated_collateral_distinct (v : ValidatedLine)
    (h : v.line = .collateral v.first [] v.second []) : v.first ≠ v.second := by
  cases v with
  | mk Parent parent_irreflexive parent_acyclic root first second line valid =>
    cases line with
    | direct child rest => cases h
    | collateral left ls right rs =>
      simp only at h
      cases h
      exact valid.2.2.1

theorem self_collateral_rejected (v : ValidatedLine) (a : PhysicalPersonId)
    (h : v.line = .collateral a [] a []) : False := by
  cases v with
  | mk Parent parent_irreflexive parent_acyclic root first second line valid =>
    cases line with
    | direct child rest => cases h
    | collateral left ls right rs =>
      cases h
      have hfirst : first = a := by simpa [pathEnd] using valid.1
      have hsecond : second = a := by simpa [pathEnd] using valid.2.1
      exact valid.2.2.1 (hfirst.trans hsecond.symm)

theorem parent_cycle_rejected (v : ValidatedLine) (a b : PhysicalPersonId)
    (ab : v.Parent a b) (ba : v.Parent b a) : False := by
  have path : parentPath v.Parent a [b, a] := ⟨ab, ba⟩
  exact v.parent_acyclic a [b, a] path (by simp)

theorem three_edge_cycle_rejected (v : ValidatedLine)
    (a b c : PhysicalPersonId) (ab : v.Parent a b)
    (bc : v.Parent b c) (ca : v.Parent c a) : False := by
  have path : parentPath v.Parent a [b, c, a] := ⟨ab, ⟨bc, ca⟩⟩
  exact v.parent_acyclic a [b, c, a] path (by simp)

theorem repeated_direct_node_rejected (v : ValidatedLine)
    (a : PhysicalPersonId) (h : v.line = .direct a [a]) : False := by
  cases v with
  | mk Parent irreflexive acyclic root first second line valid =>
    cases line with
    | collateral l ls r rs => cases h
    | direct child rest =>
      cases h
      have nodup := valid.2.2.2
      simp at nodup

theorem overlapping_collateral_rejected (v : ValidatedLine)
    (a b : PhysicalPersonId) (h : v.line = .collateral a [] a [b]) : False := by
  cases v with
  | mk Parent irreflexive acyclic root first second line valid =>
    cases line with
    | direct child rest => cases h
    | collateral l ls r rs =>
      cases h
      have disjoint := valid.2.2.2.2.2.2.2
      exact disjoint a (by simp) (by simp)

def nonDispensableClassification (v : ValidatedLine) : Bool :=
  CanonLaw.BookIV.Canon1078.nonDispensableConsanguinity
    (decide (v.classification.1 = .direct))
    (decide (v.classification = (.collateral, 2)))

theorem validated_siblings_nondispensable (v : ValidatedLine)
    (h : v.line = .collateral v.first [] v.second []) :
    nonDispensableClassification v = true := by
  simp [nonDispensableClassification, ValidatedLine.classification,
    kinshipMeasure, h, CanonLaw.BookI.Kinship.measure,
    CanonLaw.BookIV.Canon1078.nonDispensableConsanguinity]

end CanonLaw.Ontology
