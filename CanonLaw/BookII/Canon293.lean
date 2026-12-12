import Std

namespace CanonLaw.BookII.Canon293

/- Canon 293: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Required route for reenrollment as cleric after state loss. -/
def reenrollmentGate (apostolicRescript : Bool) : Bool :=
  apostolicRescript

end CanonLaw.BookII.Canon293
