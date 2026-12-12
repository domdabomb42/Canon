import Std

namespace CanonLaw.BookII.Canon531

/- Canon 531: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Offerings allocation. -/
def parochialAccountDuty (parochialFunction : Bool) (offering : Bool) (voluntaryOffering : Bool) (contraryDonorIntentCertain : Bool) : Bool :=
  (parochialFunction && offering && (!(voluntaryOffering && contraryDonorIntentCertain)))

/-- Sufficient local test: fixing offering = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parochialAccountDuty_blocked (parochialFunction : Bool) (voluntaryOffering : Bool) (contraryDonorIntentCertain : Bool) :
    parochialAccountDuty parochialFunction false voluntaryOffering contraryDonorIntentCertain = false := by
  cases parochialFunction <;> cases voluntaryOffering <;> cases contraryDonorIntentCertain <;> decide

/-- Sufficient local test: fixing parochialFunction = true, offering = true, contraryDonorIntentCertain = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parochialAccountDuty_sufficient (voluntaryOffering : Bool) :
    parochialAccountDuty true true voluntaryOffering false = true := by
  cases voluntaryOffering <;> decide

/-- Bishop regulates allocation and remuneration after hearing council. -/
def offeringsAllocationLegislationGate (diocesanBishop : Bool) (presbyteralCouncilHeard : Bool) : Bool :=
  (diocesanBishop && presbyteralCouncilHeard)

/-- Sufficient local test: fixing presbyteralCouncilHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem offeringsAllocationLegislationGate_blocked (diocesanBishop : Bool) :
    offeringsAllocationLegislationGate diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon531
