import Std

namespace CanonLaw.BookVII.Canon1733

/- Canon 1733: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: superior urges settlement. -/
def equitableSolutionUrgingDuty (recourseAlreadyFiled : Bool) (hopeOfFavorableResolution : Bool) : Bool :=
  (recourseAlreadyFiled && hopeOfFavorableResolution)

/-- Sufficient local test: fixing hopeOfFavorableResolution = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem equitableSolutionUrgingDuty_blocked (recourseAlreadyFiled : Bool) :
    equitableSolutionUrgingDuty recourseAlreadyFiled false = false := by
  cases recourseAlreadyFiled <;> decide

/-- §1: strongly recommended equitable resolution rather than unconditional legal duty. -/
def settlementEncouragement (claimsAggrievement : Bool) : Bool :=
  claimsAggrievement

/-- §2: conference can require diocesan standing office or council. -/
def conferenceEquityOfficeCompetence (conference : Bool) : Bool :=
  conference

/-- §2: local initiative remains possible. -/
def bishopEquityOfficeCompetence (bishop : Bool) (conferenceDidNotRequire : Bool) : Bool :=
  (bishop && conferenceDidNotRequire)

/-- Sufficient local test: fixing conferenceDidNotRequire = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopEquityOfficeCompetence_blocked (bishop : Bool) :
    bishopEquityOfficeCompetence bishop false = false := by
  cases bishop <;> decide

/-- §3: particularly appropriate assistance while period remains open. -/
def equityOfficeAssistanceGate (revocationRequested : Bool) (recourseTermNotElapsed : Bool) : Bool :=
  (revocationRequested && recourseTermNotElapsed)

/-- Sufficient local test: fixing recourseTermNotElapsed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem equityOfficeAssistanceGate_blocked (revocationRequested : Bool) :
    equityOfficeAssistanceGate revocationRequested false = false := by
  cases revocationRequested <;> decide

end CanonLaw.BookVII.Canon1733
