import CanonLaw.Stage4.ProceduralFramework

namespace CanonLaw.BookVII.ProceduralRules

open CanonLaw.Stage4.ProceduralFramework

inductive Forum where
  | ecclesiastical | civil | diocesanTribunal | appellateTribunal
  | administrativeSuperior | administrativeTribunal
  deriving DecidableEq, Repr

inductive TrialObject where
  | spiritualRight | juridicFact | ecclesiasticalOffense | merelyCivilMarriageEffect
  deriving DecidableEq, Repr

/-- c.1400 §2 limits the forum available for a controversy arising from an
administrative act. The fact that an act is administrative is a supplied
classification, not a conclusion of this predicate. -/
def administrativeForumPermitted (isAdministrativeAct : Bool) (forum : Forum) : Bool :=
  !isAdministrativeAct || forum == .administrativeSuperior || forum == .administrativeTribunal

theorem canon1400_administrative_act_excludes_ordinary_courts
    (forum : Forum) (h : administrativeForumPermitted true forum = true) :
    forum = .administrativeSuperior ∨ forum = .administrativeTribunal := by
  cases forum <;> simp [administrativeForumPermitted] at h ⊢

def ecclesiasticalForumAssigned (object : TrialObject) : Bool :=
  match object with
  | .spiritualRight | .juridicFact | .ecclesiasticalOffense => true
  | .merelyCivilMarriageEffect => false

theorem canon1401_spiritual_or_offense_object_is_assigned
    (object : TrialObject) (h : object = .spiritualRight ∨ object = .ecclesiasticalOffense) :
    ecclesiasticalForumAssigned object = true := by
  cases object <;> simp [ecclesiasticalForumAssigned] at h ⊢

/-- A claim is not admitted by this ordinary path unless competence and the
petition threshold have both been established. -/
def ordinaryAdmissionGate (competent : Bool) (petitionAdequate : Bool) : Bool :=
  competent && petitionAdequate

theorem admission_requires_both_thresholds (competent adequate : Bool)
    (h : ordinaryAdmissionGate competent adequate = true) : competent = true ∧ adequate = true := by
  cases competent <;> cases adequate <;> simp [ordinaryAdmissionGate] at h ⊢

/-- Timeliness is an explicit judgment input: this model does not derive the
applicable period from a calendar or silently treat an unknown deadline as met. -/
def appealGate (appealAvailable deadlineSatisfied : Bool) : Bool :=
  appealAvailable && deadlineSatisfied

theorem appeal_gate_rejects_expired_action (available : Bool) :
    appealGate available false = false := by
  cases available <;> rfl

end CanonLaw.BookVII.ProceduralRules
