import Std

namespace CanonLaw.BookVII.Canon1406

/- Canon 1406: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: absolute incompetence. -/
def reservedCaseAbsoluteIncompetence (caseUnder1405 : Bool) (judgeNotCompetentReservedAuthority : Bool) : Bool :=
  (caseUnder1405 && judgeNotCompetentReservedAuthority)

/-- Sufficient local test: fixing judgeNotCompetentReservedAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reservedCaseAbsoluteIncompetence_blocked (caseUnder1405 : Bool) :
    reservedCaseAbsoluteIncompetence caseUnder1405 false = false := by
  cases caseUnder1405 <;> decide

/-- §1: distinct consequence, not mere relative incompetence. -/
def firstSeeActsTreatedAsNotPlaced (violatesCanon1404 : Bool) : Bool :=
  violatesCanon1404

end CanonLaw.BookVII.Canon1406
