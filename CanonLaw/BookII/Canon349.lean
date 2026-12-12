import Std

namespace CanonLaw.BookII.Canon349

/- Canon 349: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Corporate election function subject to special conclave law; not individual eligibility. -/
def electoralCollegeFunction (collegeOfCardinals : Bool) : Bool :=
  collegeOfCardinals

/-- Collective and individual assistance to Roman Pontiff distinct from electoral function. -/
def cardinalAssistanceFunction (collegeOfCardinals : Bool) : Bool :=
  collegeOfCardinals

end CanonLaw.BookII.Canon349
