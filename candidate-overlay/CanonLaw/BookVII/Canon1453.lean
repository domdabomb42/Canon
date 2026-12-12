import Std

namespace CanonLaw.BookVII.Canon1453

/- Canon 1453: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- One-year target without prejudice to justice, not nullity deadline. -/
def ordinaryFirstInstanceTimeTarget (months : Nat) : Bool :=
  (decide (months ≤ 12))

/-- Six-month target, subject to justice; not nullity threshold. -/
def secondInstanceTimeTarget (months : Nat) : Bool :=
  (decide (months ≤ 6))

/-- Expedite without prejudice to justice. -/
def promptAdjudicationDuty (judgeOrTribunal : Bool) : Bool :=
  judgeOrTribunal

end CanonLaw.BookVII.Canon1453
