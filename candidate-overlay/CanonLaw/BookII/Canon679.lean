import Std

namespace CanonLaw.BookII.Canon679

/- Canon 679: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Discretion and immediate referral to Holy See. -/
def residenceProhibitionGate (diocesanBishop : Bool) (mostGraveCause : Bool) (majorSuperiorInformed : Bool) (failedProvision : Bool) : Bool :=
  (diocesanBishop && mostGraveCause && majorSuperiorInformed && failedProvision)

/-- Sufficient local test: fixing failedProvision = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residenceProhibitionGate_blocked (diocesanBishop : Bool) (mostGraveCause : Bool) (majorSuperiorInformed : Bool) :
    residenceProhibitionGate diocesanBishop mostGraveCause majorSuperiorInformed false = false := by
  cases diocesanBishop <;> cases mostGraveCause <;> cases majorSuperiorInformed <;> decide

/-- Immediate report to Holy See after exercising this exceptional power. -/
def residenceProhibitionReportDuty (bishopProhibitsReligiousResidenceUnder679 : Bool) : Bool :=
  bishopProhibitsReligiousResidenceUnder679

end CanonLaw.BookII.Canon679
