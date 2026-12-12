import Std

namespace CanonLaw.BookV.Canon1309

/- Canon 1309: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Transfer to other days/churches/altars under referenced authority. -/
def massObligationTransferCompetence (competentUnder1308 : Bool) (transferForAppropriateCause : Bool) : Bool :=
  (competentUnder1308 && transferForAppropriateCause)

/-- Sufficient local test: fixing transferForAppropriateCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem massObligationTransferCompetence_blocked (competentUnder1308 : Bool) :
    massObligationTransferCompetence competentUnder1308 false = false := by
  cases competentUnder1308 <;> decide

end CanonLaw.BookV.Canon1309
