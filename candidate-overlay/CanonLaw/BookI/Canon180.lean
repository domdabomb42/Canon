import Std

namespace CanonLaw.BookI.Canon180

/- Canon 180: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Postulation route, conditions supplied. -/
def postulationGate (dispensableCustomarilyGranted : Bool) (impediment : Bool) (preferredMoreSuitable : Bool) (lawOtherwise : Bool) (compromiseDelegate : Bool) (expresslyAllowed : Bool) : Bool :=
  (dispensableCustomarilyGranted && impediment && preferredMoreSuitable && (!lawOtherwise) && ((!compromiseDelegate) || expresslyAllowed))

/-- Sufficient local test: fixing lawOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem postulationGate_blocked (dispensableCustomarilyGranted : Bool) (impediment : Bool) (preferredMoreSuitable : Bool) (compromiseDelegate : Bool) (expresslyAllowed : Bool) :
    postulationGate dispensableCustomarilyGranted impediment preferredMoreSuitable true compromiseDelegate expresslyAllowed = false := by
  cases dispensableCustomarilyGranted <;> cases impediment <;> cases preferredMoreSuitable <;> cases compromiseDelegate <;> cases expresslyAllowed <;> decide

/-- §2: commissioners cannot postulate absent expressed authorization. -/
def compromisePostulationBar (commissionedByCompromise : Bool) (postulationExpresslyAuthorized : Bool) : Bool :=
  (commissionedByCompromise && (!postulationExpresslyAuthorized))

/-- Sufficient local test: fixing postulationExpresslyAuthorized = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem compromisePostulationBar_blocked (commissionedByCompromise : Bool) :
    compromisePostulationBar commissionedByCompromise true = false := by
  cases commissionedByCompromise <;> decide

end CanonLaw.BookI.Canon180
