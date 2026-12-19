import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookII.Canon325
import CanonLaw.BookV.Canon1301

/-! Stage 7 Book II/V bridge for oversight and execution of one pious
donation or legacy. Canon 325's oversight predicate and c.1301's ordinary
executor competence/oversight are connected for the same ordinary and
disposition; contrary testamentary stipulations remain a separate effect. -/
namespace CanonLaw.Stage7.PiousGoodsIntegration

open CanonLaw.Ontology

structure PiousGoodsCase where
  canon325Ordinary : PhysicalPersonId
  canon1301Ordinary : PhysicalPersonId
  association : JuridicPersonId
  canon325DonationOrLegacy : EventId
  canon1301Disposition : EventId
  privateAssociation : Bool
  piousDonationOrLegacy : Bool
  ordinaryCompetent : Bool
  piousDisposition : Bool
  contraryStipulationToExecutorRight : Bool

def OversightByCanon325 (c : PiousGoodsCase) : Bool :=
  CanonLaw.BookII.Canon325.piousGoodsOrdinaryOversight
    c.privateAssociation c.piousDonationOrLegacy

def ExecutorCompetenceByCanon1301 (c : PiousGoodsCase) : Bool :=
  CanonLaw.BookV.Canon1301.ordinaryExecutorCompetence
    c.ordinaryCompetent c.piousDisposition

def ExecutionOversightByCanon1301 (c : PiousGoodsCase) : Bool :=
  CanonLaw.BookV.Canon1301.ordinaryExecutionOversightDuty
    c.ordinaryCompetent c.piousDisposition

def ContraryExecutorClauseEffectByCanon1301 (c : PiousGoodsCase) : Bool :=
  CanonLaw.BookV.Canon1301.contraryTestamentClauseEffect
    c.contraryStipulationToExecutorRight

/-- Under explicit shared-donation and ordinary-authority facts, c.325
oversight composes with c.1301's ordinary executor competence and oversight. -/
theorem pious_donation_oversight_and_execution_route
    (c : PiousGoodsCase)
    (sameOrdinary : c.canon325Ordinary = c.canon1301Ordinary)
    (sameDisposition : c.canon325DonationOrLegacy = c.canon1301Disposition)
    (privateAssoc : c.privateAssociation = true)
    (donation : c.piousDonationOrLegacy = true)
    (ordinary : c.ordinaryCompetent = true)
    (disposition : c.piousDisposition = true) :
    c.canon325Ordinary = c.canon1301Ordinary ∧
      c.canon325DonationOrLegacy = c.canon1301Disposition ∧
      OversightByCanon325 c = true ∧
      ExecutorCompetenceByCanon1301 c = true ∧
      ExecutionOversightByCanon1301 c = true := by
  exact ⟨sameOrdinary, sameDisposition, by simp [OversightByCanon325,
    CanonLaw.BookII.Canon325.piousGoodsOrdinaryOversight,
    ExecutorCompetenceByCanon1301,
    CanonLaw.BookV.Canon1301.ordinaryExecutorCompetence,
    ExecutionOversightByCanon1301,
    CanonLaw.BookV.Canon1301.ordinaryExecutionOversightDuty,
    privateAssoc, donation, ordinary, disposition]⟩

/-- A contrary testamentary stipulation has no effect on ordinary executor
rights in this c.1301 model and does not remove the separate c.325 oversight. -/
theorem contrary_clause_does_not_remove_oversight_or_executor_competence
    (c : PiousGoodsCase)
    (sameOrdinary : c.canon325Ordinary = c.canon1301Ordinary)
    (sameDisposition : c.canon325DonationOrLegacy = c.canon1301Disposition)
    (privateAssoc : c.privateAssociation = true)
    (donation : c.piousDonationOrLegacy = true)
    (ordinary : c.ordinaryCompetent = true)
    (disposition : c.piousDisposition = true)
    (contrary : c.contraryStipulationToExecutorRight = true) :
    c.canon325Ordinary = c.canon1301Ordinary ∧
      c.canon325DonationOrLegacy = c.canon1301Disposition ∧
      OversightByCanon325 c = true ∧
      ExecutorCompetenceByCanon1301 c = true ∧
      ContraryExecutorClauseEffectByCanon1301 c = true := by
  exact ⟨sameOrdinary, sameDisposition, by simp [OversightByCanon325,
    CanonLaw.BookII.Canon325.piousGoodsOrdinaryOversight,
    ExecutorCompetenceByCanon1301,
    CanonLaw.BookV.Canon1301.ordinaryExecutorCompetence,
    ContraryExecutorClauseEffectByCanon1301,
    CanonLaw.BookV.Canon1301.contraryTestamentClauseEffect,
    privateAssoc, donation, ordinary, disposition, contrary]⟩

/-- Concrete positive same-disposition case. -/
theorem pious_legacy_positive_case :
    let c : PiousGoodsCase := {
      canon325Ordinary := ⟨"local-ordinary-1"⟩
      canon1301Ordinary := ⟨"local-ordinary-1"⟩
      association := ⟨"private-association-1"⟩
      canon325DonationOrLegacy := ⟨"pious-legacy-1"⟩
      canon1301Disposition := ⟨"pious-legacy-1"⟩
      privateAssociation := true
      piousDonationOrLegacy := true
      ordinaryCompetent := true
      piousDisposition := true
      contraryStipulationToExecutorRight := false
    }
    c.canon325Ordinary = c.canon1301Ordinary ∧
      c.canon325DonationOrLegacy = c.canon1301Disposition ∧
      OversightByCanon325 c = true ∧
      ExecutorCompetenceByCanon1301 c = true ∧
      ExecutionOversightByCanon1301 c = true := by
  decide

end CanonLaw.Stage7.PiousGoodsIntegration
