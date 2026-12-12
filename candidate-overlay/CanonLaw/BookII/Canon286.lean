import Std

namespace CanonLaw.BookII.Canon286

/- Canon 286: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Trade/business prohibition except legitimate permission and c.288. -/
def businessBar (cleric : Bool) (tradeOrBusiness : Bool) (permission : Bool) (applicableUnder288 : Bool) : Bool :=
  (cleric && tradeOrBusiness && (!permission) && applicableUnder288)

/-- Sufficient local test: fixing applicableUnder288 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem businessBar_blocked (cleric : Bool) (tradeOrBusiness : Bool) (permission : Bool) :
    businessBar cleric tradeOrBusiness permission false = false := by
  cases cleric <;> cases tradeOrBusiness <;> cases permission <;> decide

end CanonLaw.BookII.Canon286
