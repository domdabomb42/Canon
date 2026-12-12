import Std

namespace CanonLaw.BookII.Canon545

/- Canon 545: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: permission for associated vicar. -/
def vicarAppointmentGate (necessaryOrOpportune : Bool) (pastoralCare : Bool) : Bool :=
  (necessaryOrOpportune && pastoralCare)

/-- Sufficient local test: fixing pastoralCare = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicarAppointmentGate_blocked (necessaryOrOpportune : Bool) :
    vicarAppointmentGate necessaryOrOpportune false = false := by
  cases necessaryOrOpportune <;> decide

/-- [p2] Alternative territorial, personal or functional scopes. -/
def vicarAssignmentScopeGate (parochialVicar : Bool) (wholeOrPartOrGroupOrSpecificMultiParishMinistry : Bool) : Bool :=
  (parochialVicar && wholeOrPartOrGroupOrSpecificMultiParishMinistry)

/-- Sufficient local test: fixing wholeOrPartOrGroupOrSpecificMultiParishMinistry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicarAssignmentScopeGate_blocked (parochialVicar : Bool) :
    vicarAssignmentScopeGate parochialVicar false = false := by
  cases parochialVicar <;> decide

end CanonLaw.BookII.Canon545
