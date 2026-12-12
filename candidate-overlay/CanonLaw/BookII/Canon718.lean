import Std

namespace CanonLaw.BookII.Canon718

/- Canon 718: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Book V and proper law govern. -/
def goodsLawApplies (secularInstituteGoods : Bool) : Bool :=
  secularInstituteGoods

/-- Proper law defines financial duties towards members working for institute. -/
def financialObligationsDefinitionDuty (secularInstitute : Bool) : Bool :=
  secularInstitute

end CanonLaw.BookII.Canon718
