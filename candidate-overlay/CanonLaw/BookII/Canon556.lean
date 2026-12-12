import Std

namespace CanonLaw.BookII.Canon556

/- Canon 556: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Defined category, not appointment proof. -/
def rectorCategory (priest : Bool) (churchEntrusted : Bool) (neitherParochialNorCapitular : Bool) (notAnnexedToReligiousHouseWithServices : Bool) : Bool :=
  (priest && churchEntrusted && neitherParochialNorCapitular && notAnnexedToReligiousHouseWithServices)

/-- Sufficient local test: fixing notAnnexedToReligiousHouseWithServices = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rectorCategory_blocked (priest : Bool) (churchEntrusted : Bool) (neitherParochialNorCapitular : Bool) :
    rectorCategory priest churchEntrusted neitherParochialNorCapitular false = false := by
  cases priest <;> cases churchEntrusted <;> cases neitherParochialNorCapitular <;> decide

end CanonLaw.BookII.Canon556
