import Std

namespace CanonLaw.BookII.Canon249

/- Canon 249: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Duty to provide native language, Latin and suitable useful/necessary foreign-language formation. -/
def languageFormationDuty (priestlyFormationProgram : Bool) : Bool :=
  priestlyFormationProgram

/-- Distinct native-language, Latin and relevant foreign-language instructional duties; actual competency evidence external. -/
def nativeLatinAndUsefulLanguageDuty (seminaryProgram : Bool) : Bool :=
  seminaryProgram

end CanonLaw.BookII.Canon249
