import Std

namespace CanonLaw.BookIV.Canon1075

/- Canon 1075: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: only supreme authority establishes other impediments for baptized. -/
def newImpedimentCompetence (supremeChurchAuthority : Bool) : Bool :=
  supremeChurchAuthority

/-- p1: Exclusive competence to declare divine-law prohibitions and invalidity authentically. -/
def divineMarriageLawDeclarationCompetence (supremeChurchAuthority : Bool) : Bool :=
  supremeChurchAuthority

end CanonLaw.BookIV.Canon1075
