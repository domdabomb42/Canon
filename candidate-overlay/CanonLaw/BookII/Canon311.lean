import Std

namespace CanonLaw.BookII.Canon311

/- Canon 311: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty to coordinate association's assistance to diocesan apostolate. -/
def apostolicCooperationDuty (instituteMember : Bool) (presidesOrAssistsLinkedAssociation : Bool) : Bool :=
  (instituteMember && presidesOrAssistsLinkedAssociation)

/-- Sufficient local test: fixing presidesOrAssistsLinkedAssociation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem apostolicCooperationDuty_blocked (instituteMember : Bool) :
    apostolicCooperationDuty instituteMember false = false := by
  cases instituteMember <;> decide

/-- Cooperate with associations in diocese under local ordinary direction; not a governance transfer. -/
def linkedAssociationDiocesanCooperationDuty (religiousInstituteMember : Bool) (assistsLinkedAssociation : Bool) : Bool :=
  (religiousInstituteMember && assistsLinkedAssociation)

/-- Sufficient local test: fixing assistsLinkedAssociation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem linkedAssociationDiocesanCooperationDuty_blocked (religiousInstituteMember : Bool) :
    linkedAssociationDiocesanCooperationDuty religiousInstituteMember false = false := by
  cases religiousInstituteMember <;> decide

end CanonLaw.BookII.Canon311
