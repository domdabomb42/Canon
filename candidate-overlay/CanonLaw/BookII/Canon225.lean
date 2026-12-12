import Std

namespace CanonLaw.BookII.Canon225

/- Canon 225: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1–2: lay apostolate right/duty and temporal order duty. -/
def layApostolateDuty (layFaithful : Bool) : Bool :=
  layFaithful

/-- §1: stronger duty in circumstances where lay action is indispensable. -/
def layApostolateIntensifiedDuty (layFaithful : Bool) (onlyThroughThemGospelHeard : Bool) : Bool :=
  (layFaithful && onlyThroughThemGospelHeard)

/-- Sufficient local test: fixing onlyThroughThemGospelHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layApostolateIntensifiedDuty_blocked (layFaithful : Bool) :
    layApostolateIntensifiedDuty layFaithful false = false := by
  cases layFaithful <;> decide

/-- §2: distinct duty concerning temporal life. -/
def temporalOrderDuty (layFaithful : Bool) (ownConditionRelevant : Bool) : Bool :=
  (layFaithful && ownConditionRelevant)

/-- Sufficient local test: fixing ownConditionRelevant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporalOrderDuty_blocked (layFaithful : Bool) :
    temporalOrderDuty layFaithful false = false := by
  cases layFaithful <;> decide

/-- [p1] Independent right; associated and individual exercise possible. -/
def layApostolateRight (layFaithful : Bool) : Bool :=
  layFaithful

end CanonLaw.BookII.Canon225
