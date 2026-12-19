import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookVI.Canon1321
import CanonLaw.BookVI.Canon1323
import CanonLaw.BookVI.Canon1324
import CanonLaw.BookVI.Canon1342
import CanonLaw.BookVII.Canon1720

/-! Stage 7 bridge: penal responsibility and penal procedure use one typed
offender/offense identity while retaining separate substantive and procedural
predicates. The shared identifiers establish case identity only; factual
findings and source interpretation remain explicit inputs. -/
namespace CanonLaw.Stage7.PenalIntegration

open CanonLaw.Ontology

structure PenalMatter where
  canon1720Offender : PhysicalPersonId
  canon1321Offender : PhysicalPersonId
  canon1342Offender : PhysicalPersonId
  canon1720Offense : EventId
  canon1321Delict : EventId
  canon1342Delict : EventId
  completedYears : Nat
  externalViolation : Bool
  graveImputability : Bool
  culpableOrMalicious : Bool
  exemptionUnderCanon1323 : Bool
  mitigationUnderCanon1324 : Bool
  defenseOpportunity : Bool
  properSummonsNeglected : Bool
  proofsWeighedWithTwoAssessors : Bool
  delictCertain : Bool
  actionNotExtinguished : Bool
  reasonsStated : Bool
  normsObserved : Bool
  justReasonsAgainstTrial : Bool
  defenseObserved : Bool
  moralCertainty : Bool
  /-- Source/fact review must justify this link for the identified offense. -/
  certaintyEntailsExternalViolation : delictCertain = true → externalViolation = true

def Canon1321NecessaryThreshold (m : PenalMatter) : Bool :=
  CanonLaw.BookVI.Canon1321.punishmentNecessaryGate m.externalViolation
    m.graveImputability m.culpableOrMalicious

def Canon1323Exempt (m : PenalMatter) : Bool :=
  CanonLaw.BookVI.Canon1323.ageExemption m.completedYears ||
    m.exemptionUnderCanon1323

def Canon1324Mitigated (m : PenalMatter) : Bool :=
  CanonLaw.BookVI.Canon1324.minorMitigation m.completedYears ||
    m.mitigationUnderCanon1324

/-- A narrow automatic-penalty screen, not a guilt finding or a judgment that
another penalty may or must be imposed. -/
def AutomaticPenaltyScreen (m : PenalMatter) : Bool :=
  Canon1321NecessaryThreshold m && !Canon1323Exempt m &&
    !CanonLaw.BookVI.Canon1324.automaticPenaltyExcluded (Canon1324Mitigated m)

def Canon1720DecreeProcedureReady (m : PenalMatter) : Bool :=
  CanonLaw.BookVII.Canon1720.extrajudicialDecreeGate
    m.defenseOpportunity m.properSummonsNeglected
    m.proofsWeighedWithTwoAssessors m.delictCertain
    m.actionNotExtinguished m.reasonsStated m.normsObserved

def Canon1342NecessaryDecreeGate (m : PenalMatter) : Bool :=
  CanonLaw.BookVI.Canon1342.extraJudicialPenaltyNecessaryGate
    m.justReasonsAgainstTrial m.defenseObserved m.moralCertainty
    (Canon1720DecreeProcedureReady m)

/-- Derive c.1342's `procedure1720Observed` premise from the same matter's
c.1720 procedure gate. Other c.1342 requirements remain explicit; this is a
necessary local gate, not a guilt, penalty, or lawfulness judgment. -/
theorem c1720_procedure_supplies_c1342_procedure_premise
    (m : PenalMatter)
    (sameOffender : m.canon1720Offender = m.canon1342Offender)
    (sameOffense : m.canon1720Offense = m.canon1342Delict)
    (reasons : m.justReasonsAgainstTrial = true)
    (defense : m.defenseObserved = true)
    (certainty : m.moralCertainty = true)
    (ready : Canon1720DecreeProcedureReady m = true) :
    m.canon1720Offender = m.canon1342Offender ∧
      m.canon1720Offense = m.canon1342Delict ∧
      Canon1342NecessaryDecreeGate m = true := by
  exact ⟨sameOffender, sameOffense, by simp [Canon1342NecessaryDecreeGate,
    CanonLaw.BookVI.Canon1342.extraJudicialPenaltyNecessaryGate,
    reasons, defense, certainty, ready]⟩

/-- c.1720 procedural readiness alone does not satisfy c.1342's independent
just-reasons condition. -/
theorem c1720_ready_without_just_reasons_fails_c1342_gate
    (m : PenalMatter)
    (sameOffender : m.canon1720Offender = m.canon1342Offender)
    (sameOffense : m.canon1720Offense = m.canon1342Delict)
    (notJustified : m.justReasonsAgainstTrial = false)
    (defense : m.defenseObserved = true)
    (certainty : m.moralCertainty = true)
    (ready : Canon1720DecreeProcedureReady m = true) :
    m.canon1720Offender = m.canon1342Offender ∧
      m.canon1720Offense = m.canon1342Delict ∧
      Canon1720DecreeProcedureReady m = true ∧
      Canon1342NecessaryDecreeGate m = false := by
  exact ⟨sameOffender, sameOffense, ⟨ready, by
    simp [Canon1342NecessaryDecreeGate,
      CanonLaw.BookVI.Canon1342.extraJudicialPenaltyNecessaryGate,
      notJustified, defense, certainty, ready]⟩⟩

theorem decree_procedure_readiness_requires_external_violation
    (m : PenalMatter)
    (sameOffender : m.canon1720Offender = m.canon1321Offender)
    (sameOffense : m.canon1720Offense = m.canon1321Delict)
    (ready : Canon1720DecreeProcedureReady m = true) :
    m.canon1720Offender = m.canon1321Offender ∧
      m.canon1720Offense = m.canon1321Delict ∧
      m.externalViolation = true := by
  have certain : m.delictCertain = true := by
    simp [Canon1720DecreeProcedureReady,
      CanonLaw.BookVII.Canon1720.extrajudicialDecreeGate] at ready
    exact ready.1.1.1.2
  exact ⟨sameOffender, sameOffense, m.certaintyEntailsExternalViolation certain⟩

/-- Procedural readiness does not supply grave imputability: the Book VI
necessary threshold can fail while the Book VII procedure gate is satisfied. -/
theorem procedure_ready_does_not_establish_grave_imputability
    (m : PenalMatter)
    (sameOffender : m.canon1720Offender = m.canon1321Offender)
    (sameOffense : m.canon1720Offense = m.canon1321Delict)
    (ready : Canon1720DecreeProcedureReady m = true)
    (notGrave : m.graveImputability = false) :
    m.canon1720Offender = m.canon1321Offender ∧
      m.canon1720Offense = m.canon1321Delict ∧
      Canon1720DecreeProcedureReady m = true ∧
      Canon1321NecessaryThreshold m = false := by
  exact ⟨sameOffender, sameOffense, ready, by simp [Canon1321NecessaryThreshold,
      CanonLaw.BookVI.Canon1321.punishmentNecessaryGate, notGrave]
      ⟩

/-- Concrete counterexample on a single identified matter: external violation
and procedural prerequisites hold, but grave imputability is absent, so the
Book VI necessary threshold fails. -/
theorem same_matter_procedure_without_liability_threshold :
    let m : PenalMatter := {
      canon1720Offender := ⟨"offender-1"⟩
      canon1321Offender := ⟨"offender-1"⟩
      canon1342Offender := ⟨"offender-1"⟩
      canon1720Offense := ⟨"offense-1"⟩
      canon1321Delict := ⟨"offense-1"⟩
      canon1342Delict := ⟨"offense-1"⟩
      completedYears := 30
      externalViolation := true
      graveImputability := false
      culpableOrMalicious := true
      exemptionUnderCanon1323 := false
      mitigationUnderCanon1324 := false
      defenseOpportunity := true
      properSummonsNeglected := false
      proofsWeighedWithTwoAssessors := true
      delictCertain := true
      actionNotExtinguished := true
      reasonsStated := true
      normsObserved := true
      justReasonsAgainstTrial := false
      defenseObserved := true
      moralCertainty := true
      certaintyEntailsExternalViolation := fun _ => rfl
    }
    m.canon1720Offender = m.canon1321Offender ∧
      m.canon1720Offense = m.canon1321Delict ∧
      Canon1720DecreeProcedureReady m = true ∧
      Canon1321NecessaryThreshold m = false ∧
      AutomaticPenaltyScreen m = false := by
  decide

/-- A mitigating circumstance blocks the automatic route while leaving the
Book VI necessary threshold and Book VII procedural readiness distinct. -/
theorem mitigation_blocks_automatic_route
    (m : PenalMatter)
    (threshold : Canon1321NecessaryThreshold m = true)
    (mitigated : Canon1324Mitigated m = true) :
    AutomaticPenaltyScreen m = false := by
  simp [AutomaticPenaltyScreen, threshold, CanonLaw.BookVI.Canon1324.automaticPenaltyExcluded,
    mitigated]

end CanonLaw.Stage7.PenalIntegration
