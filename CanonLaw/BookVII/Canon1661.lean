import Std

namespace CanonLaw.BookVII.Canon1661

/- Canon 1661: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: hearing within thirty days after citation stage. -/
def oralHearingTimeGate (days : Nat) : Bool :=
  (decide (days ≤ 30))

/-- p2: At least three days before hearing. -/
def oralHearingWrittenStatementOpportunity (citationNotice : Bool) (statementBeforeHearingDays : Nat) : Bool :=
  (citationNotice && (decide (statementBeforeHearingDays ≥ 3)))

/-- Examine acts, establish doubt, cite for hearing within thirty days. -/
def oralHearingCitationDuty (responsePeriodsElapsed : Bool) : Bool :=
  responsePeriodsElapsed

end CanonLaw.BookVII.Canon1661
