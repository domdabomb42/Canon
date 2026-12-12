import Std

namespace CanonLaw.BookI.Canon85

/- Canon 85: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Classification; divine law excluded. -/
def dispensationClassification (merelyEcclesiastical : Bool) (particularCase : Bool) (relaxation : Bool) : Bool :=
  (merelyEcclesiastical && particularCase && relaxation)

/-- Sufficient local test: fixing relaxation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dispensationClassification_blocked (merelyEcclesiastical : Bool) (particularCase : Bool) :
    dispensationClassification merelyEcclesiastical particularCase false = false := by
  cases merelyEcclesiastical <;> cases particularCase <;> decide

/-- Authority within adjudicated limits of grant/delegation. -/
def issuerAuthorized (executive : Bool) (competent : Bool) (powerByLaw : Bool) (powerByDelegation : Bool) : Bool :=
  ((executive && competent) || powerByLaw || powerByDelegation)

/-- Sufficient local test: fixing competent = false, powerByLaw = false, powerByDelegation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem issuerAuthorized_blocked (executive : Bool) :
    issuerAuthorized executive false false false = false := by
  cases executive <;> decide

/-- Sufficient local test: fixing powerByDelegation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem issuerAuthorized_sufficient (executive : Bool) (competent : Bool) (powerByLaw : Bool) :
    issuerAuthorized executive competent powerByLaw true = true := by
  cases executive <;> cases competent <;> cases powerByLaw <;> decide

end CanonLaw.BookI.Canon85
