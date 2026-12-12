import Std

namespace CanonLaw.BookII.Canon516

/- Canon 516: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: default equivalence. -/
def quasiParishEquivalence (quasiParish : Bool) (contraryLegalProvision : Bool) : Bool :=
  (quasiParish && (!contraryLegalProvision))

/-- Sufficient local test: fixing contraryLegalProvision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem quasiParishEquivalence_blocked (quasiParish : Bool) :
    quasiParishEquivalence quasiParish true = false := by
  cases quasiParish <;> decide

/-- [p2] Care in another form. -/
def alternativePastoralCareDuty (diocesanBishop : Bool) (communityCannotBeParishOrQuasi : Bool) : Bool :=
  (diocesanBishop && communityCannotBeParishOrQuasi)

/-- Sufficient local test: fixing communityCannotBeParishOrQuasi = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem alternativePastoralCareDuty_blocked (diocesanBishop : Bool) :
    alternativePastoralCareDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon516
