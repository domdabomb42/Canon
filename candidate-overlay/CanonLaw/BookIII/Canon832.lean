import Std

namespace CanonLaw.BookIII.Canon832

/- Canon 832: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann822-833_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Additional permission under constitutions. -/
def religiousPublicationPermission (religiousMember : Bool) (faithOrMoralsWriting : Bool) (majorSuperiorPermission : Bool) : Bool :=
  (religiousMember && faithOrMoralsWriting && majorSuperiorPermission)

/-- Sufficient local test: fixing majorSuperiorPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousPublicationPermission_blocked (religiousMember : Bool) (faithOrMoralsWriting : Bool) :
    religiousPublicationPermission religiousMember faithOrMoralsWriting false = false := by
  cases religiousMember <;> cases faithOrMoralsWriting <;> decide

end CanonLaw.BookIII.Canon832
