import Std

namespace CanonLaw.BookII.Canon333

/- Canon 333: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: excludes appeal and recourse from the identified pontifical decision. -/
def appealProhibited (pontificalSentenceOrDecree : Bool) : Bool :=
  pontificalSentenceOrDecree

/-- [p1] Ordinary primacy in particular churches; does not eliminate bishops' own competence. -/
def particularChurchPrimacy (romanPontiff : Bool) : Bool :=
  romanPontiff

/-- [p2] Communion with bishops; determines whether personal or collegial mode of exercise. -/
def papalExerciseFreedom (romanPontiff : Bool) : Bool :=
  romanPontiff

end CanonLaw.BookII.Canon333
