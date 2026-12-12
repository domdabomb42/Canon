import Std

namespace CanonLaw.BookIV.Canon1200

/- Canon 1200: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1191-1204_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: oath extorted null. -/
def oathNullity (malice : Bool) (force : Bool) (graveFear : Bool) : Bool :=
  (malice || force || graveFear)

/-- Sufficient local test: fixing graveFear = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oathNullity_sufficient (malice : Bool) (force : Bool) :
    oathNullity malice force true = true := by
  cases malice <;> cases force <;> decide

/-- p1: Religious obligation to fulfill, subject to cessation. -/
def freePromissoryOathDuty (freelySworeToAct : Bool) : Bool :=
  freelySworeToAct

end CanonLaw.BookIV.Canon1200
