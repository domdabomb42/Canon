import Std

namespace CanonLaw.BookII.Canon296

/- Canon 296: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Historical witness: lay cooperation via agreement; amended provision including c.107 reservation not modeled. -/
def cooperationAgreementRoute (layPerson : Bool) (agreementWithPrelature : Bool) : Bool :=
  (layPerson && agreementWithPrelature)

/-- Sufficient local test: fixing agreementWithPrelature = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cooperationAgreementRoute_blocked (layPerson : Bool) :
    cooperationAgreementRoute layPerson false = false := by
  cases layPerson <;> decide

/-- [main] 2023 added explicit c.107 qualification; older gate insufficient alone. -/
def cooperationAgreementGate2023 (layPerson : Bool) (agreement : Bool) (canon107Observed : Bool) : Bool :=
  (layPerson && agreement && canon107Observed)

/-- Sufficient local test: fixing canon107Observed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cooperationAgreementGate2023_blocked (layPerson : Bool) (agreement : Bool) :
    cooperationAgreementGate2023 layPerson agreement false = false := by
  cases layPerson <;> cases agreement <;> decide

/-- [main] Specify cooperation mode and principal obligations and rights. -/
def cooperationStatutesDuty (personalPrelature : Bool) (layCooperation : Bool) : Bool :=
  (personalPrelature && layCooperation)

/-- Sufficient local test: fixing layCooperation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cooperationStatutesDuty_blocked (personalPrelature : Bool) :
    cooperationStatutesDuty personalPrelature false = false := by
  cases personalPrelature <;> decide

end CanonLaw.BookII.Canon296
