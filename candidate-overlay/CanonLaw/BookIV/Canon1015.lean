import Std

namespace CanonLaw.BookIV.Canon1015

/- Canon 1015: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordination authorization route. -/
def properBishopGate (properBishop : Bool) (legitimateDimissorialLetters : Bool) : Bool :=
  (properBishop || legitimateDimissorialLetters)

/-- Sufficient local test: fixing legitimateDimissorialLetters = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem properBishopGate_sufficient (properBishop : Bool) :
    properBishopGate properBishop true = true := by
  cases properBishop <;> decide

/-- p2: Ordinarily ordain own subject personally. -/
def ownSubjectOrdinationDuty (properBishop : Bool) (ownSubject : Bool) (justCause : Bool) : Bool :=
  (properBishop && ownSubject && (!justCause))

/-- Sufficient local test: fixing justCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ownSubjectOrdinationDuty_blocked (properBishop : Bool) (ownSubject : Bool) :
    ownSubjectOrdinationDuty properBishop ownSubject true = false := by
  cases properBishop <;> cases ownSubject <;> decide

/-- p2: Required indult route for Latin bishop ordaining Eastern subject; not sufficiency. -/
def easternSubjectLiceityIndult (easternSubject : Bool) (apostolicIndult : Bool) : Bool :=
  (easternSubject && apostolicIndult)

/-- Sufficient local test: fixing apostolicIndult = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem easternSubjectLiceityIndult_blocked (easternSubject : Bool) :
    easternSubjectLiceityIndult easternSubject false = false := by
  cases easternSubject <;> decide

/-- p3: Ordination competence route. -/
def letterGrantCompetentBishopOrdination (canGrantDimissorialLetters : Bool) (episcopalCharacter : Bool) : Bool :=
  (canGrantDimissorialLetters && episcopalCharacter)

/-- Sufficient local test: fixing episcopalCharacter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem letterGrantCompetentBishopOrdination_blocked (canGrantDimissorialLetters : Bool) :
    letterGrantCompetentBishopOrdination canGrantDimissorialLetters false = false := by
  cases canGrantDimissorialLetters <;> decide

end CanonLaw.BookIV.Canon1015
