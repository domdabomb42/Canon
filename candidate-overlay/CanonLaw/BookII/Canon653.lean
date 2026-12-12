import Std

namespace CanonLaw.BookII.Canon653

/- Canon 653: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: discretionary extension limit. -/
def probationExtensionGate (doubtSuitability : Bool) (majorSuperior : Bool) (months : Nat) (properLaw : Bool) : Bool :=
  (doubtSuitability && majorSuperior && (decide (months ≤ 6)) && properLaw)

/-- [p1] May leave freely, distinct from post-profession departure. -/
def noviceFreedomToDepart (novice : Bool) : Bool :=
  novice

/-- [p1] Competent authority may dismiss; other law applies. -/
def noviceDismissalCompetence (novice : Bool) (competentInstituteAuthority : Bool) : Bool :=
  (novice && competentInstituteAuthority)

/-- Sufficient local test: fixing competentInstituteAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem noviceDismissalCompetence_blocked (novice : Bool) :
    noviceDismissalCompetence novice false = false := by
  cases novice <;> decide

/-- [p2] Admission to temporary profession; separate validity conditions under c.656. -/
def novitiateCompletionAdmissionDuty (novitiateEnded : Bool) (suitable : Bool) : Bool :=
  (novitiateEnded && suitable)

/-- Sufficient local test: fixing suitable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem novitiateCompletionAdmissionDuty_blocked (novitiateEnded : Bool) :
    novitiateCompletionAdmissionDuty novitiateEnded false = false := by
  cases novitiateEnded <;> decide

end CanonLaw.BookII.Canon653
