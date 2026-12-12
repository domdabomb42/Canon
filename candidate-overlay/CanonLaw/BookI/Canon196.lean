import Std

namespace CanonLaw.BookI.Canon196

/- Canon 196: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: penal privation subject to law; effectiveness under penal canons. -/
def privationGate (penaltyForDelict : Bool) (accordingToLaw : Bool) : Bool :=
  (penaltyForDelict && accordingToLaw)

/-- Sufficient local test: fixing accordingToLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privationGate_blocked (penaltyForDelict : Bool) :
    privationGate penaltyForDelict false = false := by
  cases penaltyForDelict <;> decide

/-- §2: effect governed by penal canons, not generic administrative removal. -/
def penalEffectRegime (privationFromOffice : Bool) : Bool :=
  privationFromOffice

end CanonLaw.BookI.Canon196
