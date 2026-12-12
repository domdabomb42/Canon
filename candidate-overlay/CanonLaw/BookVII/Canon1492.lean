import Std

namespace CanonLaw.BookVII.Canon1492

/- Canon 1492: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: exception to extinction of actions. -/
def statusActionNonExtinction (actionConcerningStatusOfPersons : Bool) : Bool :=
  actionConcerningStatusOfPersons

/-- p2: Exception remains available subject to 1462; distinguish timing and cost rules. -/
def exceptionPerpetuity (proceduralException : Bool) (subjectTo1462Restriction : Bool) : Bool :=
  (proceduralException && (!subjectTo1462Restriction))

/-- Sufficient local test: fixing subjectTo1462Restriction = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exceptionPerpetuity_blocked (proceduralException : Bool) :
    exceptionPerpetuity proceduralException true = false := by
  cases proceduralException <;> decide

/-- Status actions excluded from extinction. -/
def ordinaryActionExtinction (statusAction : Bool) (prescriptionComplete : Bool) (otherLegitimateExtinction : Bool) : Bool :=
  ((!statusAction) && (prescriptionComplete || otherLegitimateExtinction))

/-- Sufficient local test: fixing statusAction = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryActionExtinction_blocked (prescriptionComplete : Bool) (otherLegitimateExtinction : Bool) :
    ordinaryActionExtinction true prescriptionComplete otherLegitimateExtinction = false := by
  cases prescriptionComplete <;> cases otherLegitimateExtinction <;> decide

/-- Sufficient local test: fixing statusAction = false, otherLegitimateExtinction = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryActionExtinction_sufficient (prescriptionComplete : Bool) :
    ordinaryActionExtinction false prescriptionComplete true = true := by
  cases prescriptionComplete <;> decide

end CanonLaw.BookVII.Canon1492
