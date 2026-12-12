import Std

namespace CanonLaw.BookVII.Canon1715

/- Canon 1715: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: either condition bars valid compromise. -/
def settlementValidityBar (publicGood : Bool) (matterNotFreelyDisposable : Bool) : Bool :=
  (publicGood || matterNotFreelyDisposable)

/-- Sufficient local test: fixing matterNotFreelyDisposable = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem settlementValidityBar_sufficient (publicGood : Bool) :
    settlementValidityBar publicGood true = true := by
  cases publicGood <;> decide

/-- p2: Observe alienation formalities when required. -/
def settlementAlienationFormalitiesDuty (ecclesiasticalTemporalGoods : Bool) (matterRequiresFormalities : Bool) : Bool :=
  (ecclesiasticalTemporalGoods && matterRequiresFormalities)

/-- Sufficient local test: fixing matterRequiresFormalities = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem settlementAlienationFormalitiesDuty_blocked (ecclesiasticalTemporalGoods : Bool) :
    settlementAlienationFormalitiesDuty ecclesiasticalTemporalGoods false = false := by
  cases ecclesiasticalTemporalGoods <;> decide

end CanonLaw.BookVII.Canon1715
