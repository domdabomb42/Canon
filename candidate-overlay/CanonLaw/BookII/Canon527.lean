import Std

namespace CanonLaw.BookII.Canon527

/- Canon 527: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: dispensation notification substitutes for possession ceremony. -/
def possessionSubstitute (ordinaryDispenses : Bool) (justCause : Bool) (parishNotified : Bool) : Bool :=
  (ordinaryDispenses && justCause && parishNotified)

/-- Sufficient local test: fixing parishNotified = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem possessionSubstitute_blocked (ordinaryDispenses : Bool) (justCause : Bool) :
    possessionSubstitute ordinaryDispenses justCause false = false := by
  cases ordinaryDispenses <;> cases justCause <;> decide

/-- [p1] Care acquired and exercise obligatory from possession. -/
def pastoralCareAcquisition (pastorPromoted : Bool) (possessionTaken : Bool) : Bool :=
  (pastorPromoted && possessionTaken)

/-- Sufficient local test: fixing possessionTaken = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastoralCareAcquisition_blocked (pastorPromoted : Bool) :
    pastoralCareAcquisition pastorPromoted false = false := by
  cases pastorPromoted <;> decide

/-- [p3] Discretionary declaration, not automatic vacancy. -/
def parishVacancyDeclarationGate (prescribedPossessionTimeElapsed : Bool) (possessionNotTaken : Bool) (justImpediment : Bool) : Bool :=
  (prescribedPossessionTimeElapsed && possessionNotTaken && (!justImpediment))

/-- Sufficient local test: fixing justImpediment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parishVacancyDeclarationGate_blocked (prescribedPossessionTimeElapsed : Bool) (possessionNotTaken : Bool) :
    parishVacancyDeclarationGate prescribedPossessionTimeElapsed possessionNotTaken true = false := by
  cases prescribedPossessionTimeElapsed <;> cases possessionNotTaken <;> decide

end CanonLaw.BookII.Canon527
