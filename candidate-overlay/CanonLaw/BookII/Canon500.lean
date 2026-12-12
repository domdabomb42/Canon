import Std

namespace CanonLaw.BookII.Canon500

/- Canon 500: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: normally consultative. -/
def consentNeeded (presbyteralCouncil : Bool) (matterExpresslyDefinedByLaw : Bool) : Bool :=
  (presbyteralCouncil && matterExpresslyDefinedByLaw)

/-- Sufficient local test: fixing matterExpresslyDefinedByLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consentNeeded_blocked (presbyteralCouncil : Bool) :
    consentNeeded presbyteralCouncil false = false := by
  cases presbyteralCouncil <;> decide

/-- [p1] Bishop convokes, presides and controls agenda. -/
def presbyteralCouncilConvocationCompetence (diocesanBishop : Bool) : Bool :=
  diocesanBishop

/-- [p2] Hear presbyteral council; consent only where expressly required. -/
def majorMatterConsultationDuty (diocesanBishop : Bool) (majorMatter : Bool) : Bool :=
  (diocesanBishop && majorMatter)

/-- Sufficient local test: fixing majorMatter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem majorMatterConsultationDuty_blocked (diocesanBishop : Bool) :
    majorMatterConsultationDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p3] Cannot act independently; publication reserved to bishop. -/
def presbyteralCouncilIndependentActBar (presbyteralCouncil : Bool) (withoutDiocesanBishop : Bool) : Bool :=
  (presbyteralCouncil && withoutDiocesanBishop)

/-- Sufficient local test: fixing withoutDiocesanBishop = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presbyteralCouncilIndependentActBar_blocked (presbyteralCouncil : Bool) :
    presbyteralCouncilIndependentActBar presbyteralCouncil false = false := by
  cases presbyteralCouncil <;> decide

end CanonLaw.BookII.Canon500
