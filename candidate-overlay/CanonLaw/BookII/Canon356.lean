import Std

namespace CanonLaw.BookII.Canon356

/- Canon 356: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Rome residence requirement. -/
def romeResidenceDuty (cardinal : Bool) (curialOffice : Bool) (diocesanBishop : Bool) : Bool :=
  (cardinal && curialOffice && (!diocesanBishop))

/-- Sufficient local test: fixing diocesanBishop = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem romeResidenceDuty_blocked (cardinal : Bool) (curialOffice : Bool) :
    romeResidenceDuty cardinal curialOffice true = false := by
  cases cardinal <;> cases curialOffice <;> decide

/-- Cardinal governing a diocese travels to Rome when summoned. -/
def cardinalRomeSummonsDuty (cardinal : Bool) (diocesanBishop : Bool) (papalSummons : Bool) : Bool :=
  (cardinal && diocesanBishop && papalSummons)

/-- Sufficient local test: fixing papalSummons = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cardinalRomeSummonsDuty_blocked (cardinal : Bool) (diocesanBishop : Bool) :
    cardinalRomeSummonsDuty cardinal diocesanBishop false = false := by
  cases cardinal <;> cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon356
