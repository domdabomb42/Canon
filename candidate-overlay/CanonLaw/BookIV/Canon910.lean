import Std

namespace CanonLaw.BookIV.Canon910

/- Canon 910: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary ministers. -/
def ordinaryCommunionMinister (bishop : Bool) (priest : Bool) (deacon : Bool) : Bool :=
  (bishop || priest || deacon)

/-- Sufficient local test: fixing deacon = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryCommunionMinister_sufficient (bishop : Bool) (priest : Bool) :
    ordinaryCommunionMinister bishop priest true = true := by
  cases bishop <;> cases priest <;> decide

/-- p2: Extraordinary ministry classification, not power to consecrate. -/
def extraordinaryCommunionMinister (acolyte : Bool) (designatedUnder230p3 : Bool) : Bool :=
  (acolyte || designatedUnder230p3)

/-- Sufficient local test: fixing designatedUnder230p3 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extraordinaryCommunionMinister_sufficient (acolyte : Bool) :
    extraordinaryCommunionMinister acolyte true = true := by
  cases acolyte <;> decide

end CanonLaw.BookIV.Canon910
