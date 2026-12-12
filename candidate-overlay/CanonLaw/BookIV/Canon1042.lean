import Std

namespace CanonLaw.BookIV.Canon1042

/- Canon 1042: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 1: simple impediment exception. -/
def marriedManImpediment (hasWife : Bool) (legitimatelyDestinedPermanentDiaconate : Bool) : Bool :=
  (hasWife && (!legitimatelyDestinedPermanentDiaconate))

/-- Sufficient local test: fixing legitimatelyDestinedPermanentDiaconate = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriedManImpediment_blocked (hasWife : Bool) :
    marriedManImpediment hasWife true = false := by
  cases hasWife <;> decide

/-- maini2: Simple impediment until both conditions met. -/
def forbiddenOfficeOrdersImpediment (forbiddenAccountableOffice : Bool) (relinquishedOffice : Bool) (renderedAccount : Bool) : Bool :=
  (forbiddenAccountableOffice && (!(relinquishedOffice && renderedAccount)))

/-- Sufficient local test: fixing forbiddenAccountableOffice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem forbiddenOfficeOrdersImpediment_blocked (relinquishedOffice : Bool) (renderedAccount : Bool) :
    forbiddenOfficeOrdersImpediment false relinquishedOffice renderedAccount = false := by
  cases relinquishedOffice <;> cases renderedAccount <;> decide

/-- Sufficient local test: fixing forbiddenAccountableOffice = true, renderedAccount = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem forbiddenOfficeOrdersImpediment_sufficient (relinquishedOffice : Bool) :
    forbiddenOfficeOrdersImpediment true relinquishedOffice false = true := by
  cases relinquishedOffice <;> decide

/-- maini3: Simple impediment. -/
def neophyteOrdersImpediment (neophyte : Bool) (sufficientlyProvenByOrdinaryJudgment : Bool) : Bool :=
  (neophyte && (!sufficientlyProvenByOrdinaryJudgment))

/-- Sufficient local test: fixing sufficientlyProvenByOrdinaryJudgment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem neophyteOrdersImpediment_blocked (neophyte : Bool) :
    neophyteOrdersImpediment neophyte true = false := by
  cases neophyte <;> decide

end CanonLaw.BookIV.Canon1042
