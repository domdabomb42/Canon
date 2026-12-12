import Std

namespace CanonLaw.BookII.Canon259

/- Canon 259: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: duty of frequent visits and oversight. -/
def visitationDuty (responsibleBishop : Bool) (seminary : Bool) : Bool :=
  (responsibleBishop && seminary)

/-- Sufficient local test: fixing seminary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem visitationDuty_blocked (responsibleBishop : Bool) :
    visitationDuty responsibleBishop false = false := by
  cases responsibleBishop <;> decide

/-- [p1] Governance allocated to relevant bishops; classify seminary consistently. -/
def seminaryGovernanceCompetence (diocesanSeminary : Bool) (diocesanBishop : Bool) (interdiocesanSeminary : Bool) (bishopsConcerned : Bool) : Bool :=
  ((diocesanSeminary && diocesanBishop) || (interdiocesanSeminary && bishopsConcerned))

/-- Sufficient local test: fixing diocesanBishop = false, bishopsConcerned = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem seminaryGovernanceCompetence_blocked (diocesanSeminary : Bool) (interdiocesanSeminary : Bool) :
    seminaryGovernanceCompetence diocesanSeminary false interdiocesanSeminary false = false := by
  cases diocesanSeminary <;> cases interdiocesanSeminary <;> decide

/-- Sufficient local test: fixing interdiocesanSeminary = true, bishopsConcerned = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem seminaryGovernanceCompetence_sufficient (diocesanSeminary : Bool) (diocesanBishop : Bool) :
    seminaryGovernanceCompetence diocesanSeminary diocesanBishop true true = true := by
  cases diocesanSeminary <;> cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon259
