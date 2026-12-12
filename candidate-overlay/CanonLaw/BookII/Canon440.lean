import Std

namespace CanonLaw.BookII.Canon440

/- Canon 440: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Subject to c.439 §2. -/
def provincialCouncilGate (majorityDiocesanBishopsJudgesOpportune : Bool) (metropolitanSeeVacant : Bool) : Bool :=
  (majorityDiocesanBishopsJudgesOpportune && (!metropolitanSeeVacant))

/-- Sufficient local test: fixing metropolitanSeeVacant = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provincialCouncilGate_blocked (majorityDiocesanBishopsJudgesOpportune : Bool) :
    provincialCouncilGate majorityDiocesanBishopsJudgesOpportune true = false := by
  cases majorityDiocesanBishopsJudgesOpportune <;> decide

/-- [p2] Prohibition regardless of majority opinion. -/
def vacantMetropolitanConvocationBar (provincialCouncil : Bool) (metropolitanSeeVacant : Bool) : Bool :=
  (provincialCouncil && metropolitanSeeVacant)

/-- Sufficient local test: fixing metropolitanSeeVacant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vacantMetropolitanConvocationBar_blocked (provincialCouncil : Bool) :
    vacantMetropolitanConvocationBar provincialCouncil false = false := by
  cases provincialCouncil <;> decide

end CanonLaw.BookII.Canon440
