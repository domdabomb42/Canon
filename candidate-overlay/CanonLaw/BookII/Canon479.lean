import Std

namespace CanonLaw.BookII.Canon479

/- Canon 479: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: default executive competence without special mandate. -/
def ordinaryExecutiveGate (vicarGeneral : Bool) (withinDiocese : Bool) (reserved : Bool) (requiresSpecialMandate : Bool) : Bool :=
  (vicarGeneral && withinDiocese && (!reserved) && (!requiresSpecialMandate))

/-- Sufficient local test: fixing requiresSpecialMandate = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryExecutiveGate_blocked (vicarGeneral : Bool) (withinDiocese : Bool) (reserved : Bool) :
    ordinaryExecutiveGate vicarGeneral withinDiocese reserved true = false := by
  cases vicarGeneral <;> cases withinDiocese <;> cases reserved <;> decide

/-- [p2] Ordinary executive competence alone; actual special mandate external. -/
def episcopalVicarExecutiveGate (episcopalVicar : Bool) (withinAssignedScope : Bool) (reservedToBishop : Bool) (reservedToVicarGeneral : Bool) (specialMandateRequired : Bool) : Bool :=
  (episcopalVicar && withinAssignedScope && (!reservedToBishop) && (!reservedToVicarGeneral) && (!specialMandateRequired))

/-- Sufficient local test: fixing specialMandateRequired = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem episcopalVicarExecutiveGate_blocked (episcopalVicar : Bool) (withinAssignedScope : Bool) (reservedToBishop : Bool) (reservedToVicarGeneral : Bool) :
    episcopalVicarExecutiveGate episcopalVicar withinAssignedScope reservedToBishop reservedToVicarGeneral true = false := by
  cases episcopalVicar <;> cases withinAssignedScope <;> cases reservedToBishop <;> cases reservedToVicarGeneral <;> decide

/-- [p3] Scope of habitual faculties and rescript execution; exceptions for express reservation or personal qualification. -/
def habitualFacultyExtension (vicar : Bool) (habitualFacultyGrantedToBishop : Bool) (executionOfApostolicRescript : Bool) (exceptionExpressOrPersonal : Bool) : Bool :=
  (vicar && (habitualFacultyGrantedToBishop || executionOfApostolicRescript) && (!exceptionExpressOrPersonal))

/-- Sufficient local test: fixing exceptionExpressOrPersonal = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem habitualFacultyExtension_blocked (vicar : Bool) (habitualFacultyGrantedToBishop : Bool) (executionOfApostolicRescript : Bool) :
    habitualFacultyExtension vicar habitualFacultyGrantedToBishop executionOfApostolicRescript true = false := by
  cases vicar <;> cases habitualFacultyGrantedToBishop <;> cases executionOfApostolicRescript <;> decide

/-- Sufficient local test: fixing vicar = true, executionOfApostolicRescript = true, exceptionExpressOrPersonal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem habitualFacultyExtension_sufficient (habitualFacultyGrantedToBishop : Bool) :
    habitualFacultyExtension true habitualFacultyGrantedToBishop true false = true := by
  cases habitualFacultyGrantedToBishop <;> decide

end CanonLaw.BookII.Canon479
