import Std

/-!
Reusable procedural state model for Book VII.  This is a formal model of a
specified ordinary judicial path, not a claim that every process uses this path.
Facts such as competence, service, timeliness, and proof are explicit inputs.
-/
namespace CanonLaw.Stage4.ProceduralFramework

inductive CaseKind where
  | contentious | penal | marriageNullity | administrativeRecourse | pastorRemoval
  deriving DecidableEq, Repr

inductive PartyRole where
  | petitioner | respondent | accused | promoterOfJustice | defenderOfBond
  | advocate | procurator | judge
  deriving DecidableEq, Repr

inductive ProceduralState where
  | initial | filed | admitted | cited | instruction | deliberation
  | decided | appealed | final | executed | rejected
  deriving DecidableEq, Repr

inductive ProceduralAct where
  | presentPetition | admitPetition | issueCitation | receiveEvidence
  | closeInstruction | renderDecision | lodgeAppeal | declareFinality
  | executeDecision | rejectPetition
  deriving DecidableEq, Repr

inductive JudgmentKind where
  | proceduralValidity | evidentiaryFinding | substantiveRuling | actualDecision
  deriving DecidableEq, Repr

/-- These records keep four questions separate; none entails another by itself. -/
structure JudgmentAssessment where
  proceduralValidityEstablished : Bool
  evidenceSufficient : Bool
  substantiveCorrectnessEstablished : Bool
  actualDecisionRecorded : Bool
  deriving DecidableEq, Repr

structure CaseFile where
  kind : CaseKind
  state : ProceduralState
  petitioner : Nat
  respondent : Option Nat
  competentTribunal : Bool
  petitionAdequate : Bool
  citationServed : Bool
  deadlineSatisfied : Bool
  evidenceReceived : Bool
  instructionClosed : Bool
  appealResolved : Bool
  appealAvailable : Bool
  assessment : JudgmentAssessment
  deriving DecidableEq, Repr

/-- One-step rules encode ordinary contentious-process gates. Special processes
must state their own rules and cannot inherit these transitions automatically. -/
def step (c : CaseFile) (a : ProceduralAct) : Option CaseFile :=
  match c.state, a with
  | .initial, .presentPetition => some { c with state := .filed }
  | .filed, .admitPetition =>
      if c.competentTribunal && c.petitionAdequate then some { c with state := .admitted } else none
  | .admitted, .issueCitation => some { c with state := .cited, citationServed := true }
  | .cited, .receiveEvidence => some { c with state := .instruction, evidenceReceived := true }
  | .instruction, .closeInstruction =>
      if c.evidenceReceived then some { c with state := .deliberation, instructionClosed := true } else none
  | .deliberation, .renderDecision =>
      if c.instructionClosed then some { c with state := .decided } else none
  | .decided, .lodgeAppeal =>
      if c.appealAvailable && c.deadlineSatisfied then some { c with state := .appealed } else none
  | .decided, .declareFinality =>
      if !c.appealAvailable || !c.deadlineSatisfied then some { c with state := .final } else none
  | .appealed, .declareFinality =>
      if c.appealResolved then some { c with state := .final } else none
  | .final, .executeDecision => some { c with state := .executed }
  | .filed, .rejectPetition => some { c with state := .rejected }
  | _, _ => none

theorem admission_requires_competence (c c' : CaseFile)
    (h : step c .admitPetition = some c') : c.competentTribunal = true := by
  cases hs : c.state <;> simp [step, hs] at h <;> simp_all

theorem admission_requires_adequate_petition (c c' : CaseFile)
    (h : step c .admitPetition = some c') : c.petitionAdequate = true := by
  cases hs : c.state <;> simp [step, hs] at h <;> simp_all

theorem appeal_requires_available_and_timely (c c' : CaseFile)
    (h : step c .lodgeAppeal = some c') : c.appealAvailable = true ∧ c.deadlineSatisfied = true := by
  cases hs : c.state <;> simp [step, hs] at h <;> simp_all

theorem cannot_execute_before_finality (c c' : CaseFile)
    (h : step c .executeDecision = some c') : c.state = .final := by
  cases hs : c.state <;> simp [step, hs] at h <;> simp_all

theorem no_admission_without_competence (c c' : CaseFile)
    (hc : c.competentTribunal = false) : step c .admitPetition ≠ some c' := by
  cases hs : c.state <;> simp [step, hs, hc]

theorem untimely_appeal_rejected (c c' : CaseFile)
    (hd : c.deadlineSatisfied = false) : step c .lodgeAppeal ≠ some c' := by
  cases hs : c.state <;> simp [step, hs, hd]

theorem evidence_does_not_entail_substantive_correctness (a : JudgmentAssessment)
    (h : a.evidenceSufficient = true) :
    ∃ b : JudgmentAssessment, b.evidenceSufficient = true ∧ b.substantiveCorrectnessEstablished = false := by
  exact ⟨{ a with substantiveCorrectnessEstablished := false }, h, rfl⟩

theorem procedural_validity_does_not_entail_actual_decision (a : JudgmentAssessment)
    (h : a.proceduralValidityEstablished = true) :
    ∃ b : JudgmentAssessment, b.proceduralValidityEstablished = true ∧ b.actualDecisionRecorded = false := by
  exact ⟨{ a with actualDecisionRecorded := false }, h, rfl⟩

end CanonLaw.Stage4.ProceduralFramework
