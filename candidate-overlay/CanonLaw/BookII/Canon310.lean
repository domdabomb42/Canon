import Std

namespace CanonLaw.BookII.Canon310

/- Canon 310: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Association as such not subject of rights/duties; members can jointly own and contract. -/
def associationNotSubject (privateAssociation : Bool) (juridicPersonality : Bool) : Bool :=
  (privateAssociation && (!juridicPersonality))

/-- Sufficient local test: fixing juridicPersonality = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem associationNotSubject_blocked (privateAssociation : Bool) :
    associationNotSubject privateAssociation true = false := by
  cases privateAssociation <;> decide

/-- [main] Members may hold rights, goods and obligations jointly; proxy route distinct. -/
def membersJointRightsRoute (privateAssociation : Bool) (noJuridicPerson : Bool) (membersActJointly : Bool) : Bool :=
  (privateAssociation && noJuridicPerson && membersActJointly)

/-- Sufficient local test: fixing membersActJointly = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem membersJointRightsRoute_blocked (privateAssociation : Bool) (noJuridicPerson : Bool) :
    membersJointRightsRoute privateAssociation noJuridicPerson false = false := by
  cases privateAssociation <;> cases noJuridicPerson <;> decide

end CanonLaw.BookII.Canon310
