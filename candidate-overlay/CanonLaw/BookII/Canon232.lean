import Std

namespace CanonLaw.BookII.Canon232

/- Canon 232: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Church's exclusive proper right and duty of formation. -/
def exclusiveChurchFormation (designatedForSacredMinistry : Bool) : Bool :=
  designatedForSacredMinistry

/-- [main] Duty to form candidates, distinct from exclusive institutional right. -/
def formationDuty (churchAuthority : Bool) : Bool :=
  churchAuthority

end CanonLaw.BookII.Canon232
