import Std

namespace CanonLaw.BookII.Canon489

/- Canon 489: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: historical retention-rule trigger, subject to other binding preservation law; summary and judgment retained. -/
def retentionRuleTrigger (moralsCriminalCase : Bool) (accusedDied : Bool) (yearsSinceCondemnation : Nat) : Bool :=
  (moralsCriminalCase && (accusedDied || (decide (yearsSinceCondemnation ≥ 10))))

/-- [p2] Retain summary and definitive sentence even when file destroyed. -/
def penalSummaryRetentionDuty (criminalMoralsDocumentsDestroyedUnder489 : Bool) : Bool :=
  criminalMoralsDocumentsDestroyedUnder489

/-- [p1] Secure separate archive or fixed locked container. -/
def secretArchiveProvisionDuty (diocesanCuria : Bool) : Bool :=
  diocesanCuria

end CanonLaw.BookII.Canon489
