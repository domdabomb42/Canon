import Std

namespace CanonLaw.BookII.Canon689

/- Canon 689: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: nonrenewal ground; §3 additional protection separate. -/
def illnessExclusionGround (temporaryProfession : Bool) (illnessExpertUnsuitability : Bool) (instituteNegligence : Bool) (instituteWork : Bool) : Bool :=
  (temporaryProfession && illnessExpertUnsuitability && (!instituteNegligence) && (!instituteWork))

/-- Sufficient local test: fixing instituteWork = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem illnessExclusionGround_blocked (temporaryProfession : Bool) (illnessExpertUnsuitability : Bool) (instituteNegligence : Bool) :
    illnessExclusionGround temporaryProfession illnessExpertUnsuitability instituteNegligence true = false := by
  cases temporaryProfession <;> cases illnessExpertUnsuitability <;> cases instituteNegligence <;> decide

/-- [p1] General exclusion rule; illness-specific protections separate. -/
def subsequentProfessionExclusionGate (temporaryTermEnded : Bool) (justCause : Bool) (competentMajorSuperior : Bool) (councilHeard : Bool) : Bool :=
  (temporaryTermEnded && justCause && competentMajorSuperior && councilHeard)

/-- Sufficient local test: fixing councilHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem subsequentProfessionExclusionGate_blocked (temporaryTermEnded : Bool) (justCause : Bool) (competentMajorSuperior : Bool) :
    subsequentProfessionExclusionGate temporaryTermEnded justCause competentMajorSuperior false = false := by
  cases temporaryTermEnded <;> cases justCause <;> cases competentMajorSuperior <;> decide

/-- [p3] No dismissal under this provision even if new profession impossible. -/
def mentalIllnessDismissalBar (religious : Bool) (temporaryVows : Bool) (mentalIllnessDuringTerm : Bool) : Bool :=
  (religious && temporaryVows && mentalIllnessDuringTerm)

/-- Sufficient local test: fixing mentalIllnessDuringTerm = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem mentalIllnessDismissalBar_blocked (religious : Bool) (temporaryVows : Bool) :
    mentalIllnessDismissalBar religious temporaryVows false = false := by
  cases religious <;> cases temporaryVows <;> decide

end CanonLaw.BookII.Canon689
