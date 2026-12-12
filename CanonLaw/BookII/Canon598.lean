import Std

namespace CanonLaw.BookII.Canon598

/- Canon 598: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: observe counsels and own law. -/
def properLawObservanceDuty (instituteMember : Bool) : Bool :=
  instituteMember

/-- [p1] Constitutions define way of observing counsels according to character/purpose. -/
def instituteCounselsSpecificationDuty (institute : Bool) : Bool :=
  institute

end CanonLaw.BookII.Canon598
