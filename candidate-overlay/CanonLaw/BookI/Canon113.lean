import Std

namespace CanonLaw.BookI.Canon113

/- Canon 113: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: divine origin of moral personality for these entities; not a general rule for every institution. -/
def divineMoralPerson (catholicChurch : Bool) (apostolicSee : Bool) : Bool :=
  (catholicChurch || apostolicSee)

/-- Sufficient local test: fixing apostolicSee = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem divineMoralPerson_sufficient (catholicChurch : Bool) :
    divineMoralPerson catholicChurch true = true := by
  cases catholicChurch <;> decide

/-- §2: juridic persons are subjects of rights and obligations suited to their nature; catalogue external. -/
def juridicPersonRightsDuties (juridicPerson : Bool) : Bool :=
  juridicPerson

end CanonLaw.BookI.Canon113
