import Std

namespace CanonLaw.BookVII.Canon1659

/- Canon 1659: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: respondent written response deadline. -/
def oralResponseTimeGate (days : Nat) : Bool :=
  (decide (days ≤ 15))

/-- p1: Three day order; respondent given fifteen days. -/
def oralCitationOrderTime (reconciliationFailed : Bool) (libellusHasBasis : Bool) (days : Nat) : Bool :=
  (reconciliationFailed && libellusHasBasis && (decide (days ≤ 3)))

/-- p2: Notification has citation effects under 1512. -/
def oralNotificationCitationEffect (notificationUnder1659p1 : Bool) : Bool :=
  notificationUnder1659p1

end CanonLaw.BookVII.Canon1659
