import Std

namespace CanonLaw.BookVII.Canon1630

/- Canon 1630: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: peremptory period before originating judge. -/
def appealIntroductionTimeGate (usefulDaysFromNotice : Nat) : Bool :=
  (decide (usefulDaysFromNotice ≤ 15))

/-- p2: Notary reduces oral appeal to writing in appellant's presence. -/
def oralAppealRecordingDuty (oralAppeal : Bool) : Bool :=
  oralAppeal

/-- Peremptory fifteen useful days before original judge. -/
def appealIntroductionForumDeadlineGate (beforeSentencingJudge : Bool) (usefulDaysFromPublicationNotice : Nat) : Bool :=
  (beforeSentencingJudge && (decide (usefulDaysFromPublicationNotice ≤ 15)))

end CanonLaw.BookVII.Canon1630
