import Std

namespace CanonLaw.BookII.Canon480

/- Canon 480: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Reports to diocesan bishop. -/
def reportDuty (generalOrEpiscopalVicar : Bool) (importantMatter : Bool) : Bool :=
  (generalOrEpiscopalVicar && importantMatter)

/-- Sufficient local test: fixing importantMatter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reportDuty_blocked (generalOrEpiscopalVicar : Bool) :
    reportDuty generalOrEpiscopalVicar false = false := by
  cases generalOrEpiscopalVicar <;> decide

/-- Vicar must not act against bishop's will and intention. -/
def vicarOppositionBar (generalOrEpiscopalVicar : Bool) (contraryToBishopWill : Bool) : Bool :=
  (generalOrEpiscopalVicar && contraryToBishopWill)

/-- Sufficient local test: fixing contraryToBishopWill = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicarOppositionBar_blocked (generalOrEpiscopalVicar : Bool) :
    vicarOppositionBar generalOrEpiscopalVicar false = false := by
  cases generalOrEpiscopalVicar <;> decide

end CanonLaw.BookII.Canon480
