import CanonLaw.BookII.Canon525
import CanonLaw.BookII.Canon695
import CanonLaw.BookVI.Canon1323
import CanonLaw.BookVI.Canon1324
import CanonLaw.BookVI.Canon1331
import CanonLaw.BookVI.Canon1335
import CanonLaw.BookVI.Canon1347
import CanonLaw.BookVI.Canon1358
import CanonLaw.BookVI.Canon1362

namespace CanonLaw.Review.BooksIIVI
open CanonLaw.BookII CanonLaw.BookVI

/-- Classified delict, not a finding that a person committed it. Canon 695 §1,
    as replaced by Recognitum Librum VI (2022). -/
inductive DismissalOffence where
  | c1395p1 | c1395p2 | c1395p3 | c1397 | c1398p1 | c1398p2 | other
  deriving DecidableEq, Repr

def dismissalDutyFor (o : DismissalOffence) (alternativeSufficient : Bool) : Bool :=
  match o with
  | .c1395p1 | .c1397 | .c1398p2 => true
  | .c1395p2 | .c1395p3 | .c1398p1 => !alternativeSufficient
  | .other => false

def dismissalForList (os : List DismissalOffence) (alternativeSufficient : Bool) : Bool :=
  os.any (fun o => dismissalDutyFor o alternativeSufficient)

theorem c1397_not_in_exception (alternative : Bool) :
    dismissalDutyFor .c1397 alternative = true := rfl

theorem c1395p1_not_in_exception (alternative : Bool) :
    dismissalDutyFor .c1395p1 alternative = true := rfl

theorem qualifying_exception_does_not_displace_other_ground :
    dismissalForList [.c1395p2, .c1397] true = true := rfl

theorem alternative_blocks_only_eligible_ground :
    dismissalForList [.c1395p2, .c1398p1] true = false := rfl

/-- Necessary local liability gate, not a proof of guilt, a penal judgment,
    or a decision about the applicability of a particular statute. -/
def liabilityRoute (ground externalViolation graveImputability deliberate negligent
    penaltyForNegligence incapable exempt : Bool) : Bool :=
  ground && externalViolation && graveImputability &&
    (deliberate || (negligent && penaltyForNegligence)) && !incapable && !exempt

def automaticRoute (liability expressAutomatic mandatoryMitigation : Bool) : Bool :=
  liability && expressAutomatic && !mandatoryMitigation

def imposedRoute (liability judgment : Bool) : Bool := liability && judgment

theorem exempt_blocks_liability (g e i d n p c : Bool) :
    liabilityRoute g e i d n p c true = false := by
  cases g <;> cases e <;> cases i <;> cases d <;> cases n <;> cases p <;> cases c <;> decide

theorem negligence_not_enough_without_express_penalty :
    liabilityRoute true true true false true false false false = false := rfl

theorem mitigation_blocks_automatic_not_all_imposed :
    automaticRoute true true true = false ∧ imposedRoute true true = true := by decide

theorem fifteen_exempt : Canon1323.ageExemption 15 = true := by decide

theorem sixteen_mitigated_not_age_exempt :
    Canon1323.ageExemption 16 = false ∧ Canon1324.minorMitigation 16 = true := by decide

theorem eighteen_not_minor_mitigation : Canon1324.minorMitigation 18 = false := by decide

inductive CensureStatus where
  | none | automaticUndeclared | automaticDeclared | imposed
  deriving DecidableEq, Repr

def imposedOrDeclared (s : CensureStatus) : Bool :=
  match s with | .automaticDeclared | .imposed => true | _ => false

/-- Canon 1335 §2: suspension of a relevant prohibition; not a global
    declaration of the validity or liceity of the act. -/
def prohibitionSuspended (s : CensureStatus) (relevant necessaryInDanger faithfulRequests : Bool) : Bool :=
  match s with
  | .none => false
  | .automaticUndeclared => relevant && (necessaryInDanger || faithfulRequests)
  | _ => relevant && necessaryInDanger

theorem undeclared_request_suspends_without_death :
    prohibitionSuspended .automaticUndeclared true false true = true := rfl

theorem declared_request_alone_insufficient :
    prohibitionSuspended .automaticDeclared true false true = false := rfl

theorem imposed_death_exception :
    prohibitionSuspended .imposed true true false = true := rfl

theorem prohibition_not_always_invalidity :
    Canon1331.governanceExerciseBar true true = true ∧
      Canon1331.governanceInvalidity false true = false := by decide

theorem repentance_promise_not_always_sufficient_for_remission :
    Canon1347.contemptPurgedGate true false true = true ∧
      Canon1358.censureRemissionGate true false = false := by decide

/-- Classification of the applicable prescription rule is supplied; special
    reserved rules are not decided by these universal-law periods. -/
inductive PrescriptionClass where
  | reserved | ordinary | seven | twenty | particular (years : Nat)
  deriving DecidableEq, Repr

def prescriptionResult (c : PrescriptionClass) (elapsed : Nat) : Option Bool :=
  match c with
  | .reserved => none
  | .ordinary => some (decide (3 ≤ elapsed))
  | .seven => some (decide (7 ≤ elapsed))
  | .twenty => some (decide (20 ≤ elapsed))
  | .particular years => some (decide (years ≤ elapsed))

def elapsedAfterResume (previous resumed : Nat) : Nat := previous + resumed

theorem reserved_not_determined (years : Nat) : prescriptionResult .reserved years = none := rfl

theorem seven_year_boundary :
    prescriptionResult .seven 6 = some false ∧ prescriptionResult .seven 7 = some true := by decide

theorem twenty_year_differs_at_seven :
    prescriptionResult .seven 7 = some true ∧ prescriptionResult .twenty 7 = some false := by decide

theorem clock_retains_prior_elapsed (previous : Nat) : elapsedAfterResume previous 0 = previous := by simp [elapsedAfterResume]

theorem institution_not_same_as_free_appointment :
    Canon525.temporaryGovernorInstitutionGate true true true = true ∧
      Canon525.temporaryGovernorAppointmentGate true true false = false := by decide

end CanonLaw.Review.BooksIIVI
