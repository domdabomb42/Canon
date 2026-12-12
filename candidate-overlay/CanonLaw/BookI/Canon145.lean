import Std

namespace CanonLaw.BookI.Canon145

/- Canon 145: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: stable function for spiritual purpose constituted by divine/ecclesiastical ordinance. -/
def officeClassification (stable : Bool) (divineOrEcclesiastical : Bool) (spiritualPurpose : Bool) : Bool :=
  (stable && divineOrEcclesiastical && spiritualPurpose)

/-- Sufficient local test: fixing spiritualPurpose = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officeClassification_blocked (stable : Bool) (divineOrEcclesiastical : Bool) :
    officeClassification stable divineOrEcclesiastical false = false := by
  cases stable <;> cases divineOrEcclesiastical <;> decide

/-- §2: source of rights and duties proper to office. -/
def officeRightsDutiesSource (office : Bool) (constitutingLaw : Bool) (competentConstitutingConferringDecree : Bool) : Bool :=
  (office && (constitutingLaw || competentConstitutingConferringDecree))

/-- Sufficient local test: fixing office = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officeRightsDutiesSource_blocked (constitutingLaw : Bool) (competentConstitutingConferringDecree : Bool) :
    officeRightsDutiesSource false constitutingLaw competentConstitutingConferringDecree = false := by
  cases constitutingLaw <;> cases competentConstitutingConferringDecree <;> decide

/-- Sufficient local test: fixing office = true, competentConstitutingConferringDecree = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officeRightsDutiesSource_sufficient (constitutingLaw : Bool) :
    officeRightsDutiesSource true constitutingLaw true = true := by
  cases constitutingLaw <;> decide

end CanonLaw.BookI.Canon145
