import Std

namespace CanonLaw.BookVII.Canon1431

/- Canon 1431: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: presumed necessary later. -/
def promoterLaterInstancePresumption (promoterIntervenedEarlierInstance : Bool) : Bool :=
  promoterIntervenedEarlierInstance

/-- p1: Bishop judges public-good risk in remaining cases. -/
def bishopPublicGoodDetermination (contentious : Bool) (lawRequiresPromoter : Bool) (natureClearlyRequiresPromoter : Bool) : Bool :=
  (contentious && (!(lawRequiresPromoter || natureClearlyRequiresPromoter)))

/-- Sufficient local test: fixing natureClearlyRequiresPromoter = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopPublicGoodDetermination_blocked (contentious : Bool) (lawRequiresPromoter : Bool) :
    bishopPublicGoodDetermination contentious lawRequiresPromoter true = false := by
  cases contentious <;> cases lawRequiresPromoter <;> decide

end CanonLaw.BookVII.Canon1431
