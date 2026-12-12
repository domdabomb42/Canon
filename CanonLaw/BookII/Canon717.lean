import Std

namespace CanonLaw.BookII.Canon717

/- Canon 717: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann710-730_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: required incorporation. -/
def supremeModeratorGate (definitivelyIncorporated : Bool) : Bool :=
  definitivelyIncorporated

/-- [p1] Set governance, terms and designation in constitutions. -/
def secularInstituteGovernanceConstitutionDuty (secularInstitute : Bool) : Bool :=
  secularInstitute

/-- [p3] Preserve unity and promote active participation. -/
def secularInstituteModeratorUnityDuty (governingModerator : Bool) : Bool :=
  governingModerator

end CanonLaw.BookII.Canon717
