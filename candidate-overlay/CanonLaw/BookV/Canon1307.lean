import Std

namespace CanonLaw.BookV.Canon1307

/- Canon 1307: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: accessible list and record. -/
def obligationRegisterDuty (piousFoundationObligations : Bool) : Bool :=
  piousFoundationObligations

/-- §1: accessible list of obligations, cross-canons preserved. -/
def accessibleObligationListDuty (piousFoundationObligations : Bool) : Bool :=
  piousFoundationObligations

/-- §2: separate records of obligation, fulfillment and offering. -/
def separateObligationRecordDuty (pastorOrRector : Bool) (piousFoundationObligations : Bool) : Bool :=
  (pastorOrRector && piousFoundationObligations)

/-- Sufficient local test: fixing piousFoundationObligations = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem separateObligationRecordDuty_blocked (pastorOrRector : Bool) :
    separateObligationRecordDuty pastorOrRector false = false := by
  cases pastorOrRector <;> decide

end CanonLaw.BookV.Canon1307
