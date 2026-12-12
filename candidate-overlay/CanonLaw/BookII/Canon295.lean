import Std

namespace CanonLaw.BookII.Canon295

/- Canon 295: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2 historical witness: formation/support duty; amended §1 and current applicability require separate verification. -/
def formationSupportDuty (prelate : Bool) (promotedUnderPrelatureTitle : Bool) : Bool :=
  (prelate && promotedUnderPrelatureTitle)

/-- Sufficient local test: fixing promotedUnderPrelatureTitle = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem formationSupportDuty_blocked (prelate : Bool) :
    formationSupportDuty prelate false = false := by
  cases prelate <;> decide

/-- [p1] 2023 amended witness: governing statutes approved or issued by Holy See. -/
def prelatureStatuteGate2023 (apostolicApprovedOrIssuedStatutes : Bool) : Bool :=
  apostolicApprovedOrIssuedStatutes

/-- [p1] Moderator endowed with faculties of ordinary; do not infer old proper-ordinary formulation. -/
def prelateModeratorFaculties2023 (prelateOfPersonalPrelature : Bool) : Bool :=
  prelateOfPersonalPrelature

/-- [p1] Seminary, incardination and promotion rights tied to service title; other ordination conditions remain. -/
def prelateSeminaryAndOrdersRights2023 (prelateOfPersonalPrelature : Bool) : Bool :=
  prelateOfPersonalPrelature

end CanonLaw.BookII.Canon295
