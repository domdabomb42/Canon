import Std

namespace CanonLaw.BookVI.Canon1375

/- Canon 1375: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: equivalent to usurpation. -/
def officeUsurpationEquivalence (officeLostOrDeprived : Bool) (unlawfullyRetainsOffice : Bool) : Bool :=
  (officeLostOrDeprived && unlawfullyRetainsOffice)

/-- Sufficient local test: fixing unlawfullyRetainsOffice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officeUsurpationEquivalence_blocked (officeLostOrDeprived : Bool) :
    officeUsurpationEquivalence officeLostOrDeprived false = false := by
  cases officeLostOrDeprived <;> decide

/-- Just penalty ground including equivalence under §2. -/
def officeUsurpationGround (usurpsEcclesiasticalOffice : Bool) : Bool :=
  usurpsEcclesiasticalOffice

end CanonLaw.BookVI.Canon1375
