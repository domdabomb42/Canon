import Std

namespace CanonLaw.BookII.Canon713

/- Canon 713: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: witness and temporal order. -/
def layApostolateFunction (laySecularInstituteMember : Bool) : Bool :=
  laySecularInstituteMember

/-- [p1] Consecration expressed in apostolate. -/
def secularMemberApostolicDuty (secularInstituteMember : Bool) : Bool :=
  secularInstituteMember

/-- [p3] Witness in presbyterium and sacred ministry. -/
def secularClericApostolicDuty (secularInstituteCleric : Bool) : Bool :=
  secularInstituteCleric

end CanonLaw.BookII.Canon713
