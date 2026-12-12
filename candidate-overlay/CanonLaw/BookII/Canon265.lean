import Std

namespace CanonLaw.BookII.Canon265

/- Canon 265: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Prohibits unattached clergy; qualifying entities include 2022 expanded route, classification supplied. -/
def unattachedClericBar (cleric : Bool) (lawfullyIncardinated : Bool) : Bool :=
  (cleric && (!lawfullyIncardinated))

/-- Sufficient local test: fixing lawfullyIncardinated = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unattachedClericBar_blocked (cleric : Bool) :
    unattachedClericBar cleric true = false := by
  cases cleric <;> decide

/-- [main] 2022 added eligible institution; no automatic incardination from membership alone. -/
def publicClericalAssociationIncardinationGate (cleric : Bool) (publicClericalAssociation : Bool) (apostolicFaculty : Bool) : Bool :=
  (cleric && publicClericalAssociation && apostolicFaculty)

/-- Sufficient local test: fixing apostolicFaculty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicClericalAssociationIncardinationGate_blocked (cleric : Bool) (publicClericalAssociation : Bool) :
    publicClericalAssociationIncardinationGate cleric publicClericalAssociation false = false := by
  cases cleric <;> cases publicClericalAssociation <;> decide

end CanonLaw.BookII.Canon265
