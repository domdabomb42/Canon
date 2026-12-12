import Std

namespace CanonLaw.BookIV.Canon1199

/- Canon 1199: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1191-1204_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: canonical oath invalid by proxy. -/
def proxyOathInvalidity (canonicalOath : Bool) (takenByProxy : Bool) : Bool :=
  (canonicalOath && takenByProxy)

/-- Sufficient local test: fixing takenByProxy = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proxyOathInvalidity_blocked (canonicalOath : Bool) :
    proxyOathInvalidity canonicalOath false = false := by
  cases canonicalOath <;> decide

/-- p1: Necessary normative conditions. -/
def oathLiceityGate (truth : Bool) (judgment : Bool) (justice : Bool) : Bool :=
  (truth && judgment && justice)

/-- Sufficient local test: fixing justice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oathLiceityGate_blocked (truth : Bool) (judgment : Bool) :
    oathLiceityGate truth judgment false = false := by
  cases truth <;> cases judgment <;> decide

end CanonLaw.BookIV.Canon1199
