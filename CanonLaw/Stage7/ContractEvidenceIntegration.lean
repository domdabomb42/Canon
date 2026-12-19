import CanonLaw.Core.Identity
import CanonLaw.Core.Acts
import CanonLaw.BookV.Canon1290
import CanonLaw.BookVII.Canon1547

/-! Stage 7 Book V/VII bridge. One identified contractual dispute carries a
separate local rule for civil-contract norm reception and a judge-directed
witness-evidence route. The model does not decide contract validity, the truth
of testimony, or evidentiary sufficiency. -/
namespace CanonLaw.Stage7.ContractEvidenceIntegration

open CanonLaw.Ontology

structure ContractEvidenceCase where
  ecclesialParty : JuridicPersonId
  dispute : EventId
  subjectUnderChurchGovernance : Bool
  noDivineLawConflict : Bool
  noCanonLawException : Bool
  judgeDirectsWitnessEvidence : Bool

def CivilContractNormsReceivedByCanon1290 (c : ContractEvidenceCase) : Bool :=
  CanonLaw.BookV.Canon1290.civilContractNormReception
    c.subjectUnderChurchGovernance c.noDivineLawConflict c.noCanonLawException

def WitnessEvidenceRouteByCanon1547 (c : ContractEvidenceCase) : Bool :=
  CanonLaw.BookVII.Canon1547.witnessProofRoute c.judgeDirectsWitnessEvidence

theorem canon1290_exception_and_canon1547_evidence_route_are_distinct
    (c : ContractEvidenceCase)
    (churchParty : c.subjectUnderChurchGovernance = true)
    (noDivineConflict : c.noDivineLawConflict = true)
    (exception : c.noCanonLawException = false)
    (judgeDirects : c.judgeDirectsWitnessEvidence = true) :
    CivilContractNormsReceivedByCanon1290 c = false ∧
      WitnessEvidenceRouteByCanon1547 c = true := by
  constructor
  · simp [CivilContractNormsReceivedByCanon1290,
      CanonLaw.BookV.Canon1290.civilContractNormReception,
      churchParty, noDivineConflict, exception]
  · simp [WitnessEvidenceRouteByCanon1547,
      CanonLaw.BookVII.Canon1547.witnessProofRoute, judgeDirects]

theorem received_contract_norms_do_not_supply_evidence_direction
    (c : ContractEvidenceCase)
    (churchParty : c.subjectUnderChurchGovernance = true)
    (noDivineConflict : c.noDivineLawConflict = true)
    (noException : c.noCanonLawException = true)
    (notDirected : c.judgeDirectsWitnessEvidence = false) :
    CivilContractNormsReceivedByCanon1290 c = true ∧
      WitnessEvidenceRouteByCanon1547 c = false := by
  constructor
  · simp [CivilContractNormsReceivedByCanon1290,
      CanonLaw.BookV.Canon1290.civilContractNormReception,
      churchParty, noDivineConflict, noException]
  · simp [WitnessEvidenceRouteByCanon1547,
      CanonLaw.BookVII.Canon1547.witnessProofRoute, notDirected]

end CanonLaw.Stage7.ContractEvidenceIntegration
