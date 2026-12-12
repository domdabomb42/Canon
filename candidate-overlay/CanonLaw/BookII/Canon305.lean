import Std

namespace CanonLaw.BookII.Canon305

/- Canon 305: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: local ordinary's vigilance; Holy See vigilance over all associations. -/
def localVigilance (diocesanAssociation : Bool) (worksInDiocese : Bool) : Bool :=
  (diocesanAssociation || worksInDiocese)

/-- Sufficient local test: fixing worksInDiocese = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem localVigilance_sufficient (diocesanAssociation : Bool) :
    localVigilance diocesanAssociation true = true := by
  cases diocesanAssociation <;> decide

/-- [p1] Vigilance and inspection, scope per law and statutes. -/
def associationInspectionRightAndDuty (competentAuthority : Bool) (association : Bool) : Bool :=
  (competentAuthority && association)

/-- Sufficient local test: fixing association = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem associationInspectionRightAndDuty_blocked (competentAuthority : Bool) :
    associationInspectionRightAndDuty competentAuthority false = false := by
  cases competentAuthority <;> decide

/-- [p2] Universal Holy See vigilance. -/
def holySeeVigilance (association : Bool) : Bool :=
  association

end CanonLaw.BookII.Canon305
