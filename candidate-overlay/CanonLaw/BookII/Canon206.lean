import Std

namespace CanonLaw.BookII.Canon206

/- Canon 206: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann204-207_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: catechumen classification; particular rights not enumerated here. -/
def catechumenRoute (explicitRequest : Bool) (underHolySpirit : Bool) : Bool :=
  (explicitRequest && underHolySpirit)

/-- Sufficient local test: fixing underHolySpirit = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catechumenRoute_blocked (explicitRequest : Bool) :
    catechumenRoute explicitRequest false = false := by
  cases explicitRequest <;> decide

/-- §2: ecclesial care and preparation; particular prerogatives require separate law. -/
def catechumenCareDuty (catechumen : Bool) (ecclesialCareResponsible : Bool) : Bool :=
  (catechumen && ecclesialCareResponsible)

/-- Sufficient local test: fixing ecclesialCareResponsible = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catechumenCareDuty_blocked (catechumen : Bool) :
    catechumenCareDuty catechumen false = false := by
  cases catechumen <;> decide

end CanonLaw.BookII.Canon206
