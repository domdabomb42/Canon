import Std

namespace CanonLaw.BookIII.Canon786

/- Canon 786: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann781-792_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Specific missionary action domain. -/
def missionaryImplantationDomain (churchNotRootedAmongPeople : Bool) : Bool :=
  churchNotRootedAmongPeople

/-- [main] Model continuation condition of implantation mission, not an exclusive definition of all missions. -/
def missionImplantationContinuing (youngChurch : Bool) (fullyConstituted : Bool) (ownPersonnel : Bool) (sufficientMeans : Bool) : Bool :=
  (youngChurch && (!(fullyConstituted && ownPersonnel && sufficientMeans)))

/-- Sufficient local test: fixing youngChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionImplantationContinuing_blocked (fullyConstituted : Bool) (ownPersonnel : Bool) (sufficientMeans : Bool) :
    missionImplantationContinuing false fullyConstituted ownPersonnel sufficientMeans = false := by
  cases fullyConstituted <;> cases ownPersonnel <;> cases sufficientMeans <;> decide

/-- Sufficient local test: fixing youngChurch = true, sufficientMeans = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionImplantationContinuing_sufficient (fullyConstituted : Bool) (ownPersonnel : Bool) :
    missionImplantationContinuing true fullyConstituted ownPersonnel false = true := by
  cases fullyConstituted <;> cases ownPersonnel <;> decide

end CanonLaw.BookIII.Canon786
