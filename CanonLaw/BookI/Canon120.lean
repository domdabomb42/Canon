import Std

namespace CanonLaw.BookI.Canon120

/- Canon 120: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: extinction grounds; foundation cessation per statutes supplied. -/
def extinctionGround (lawfulSuppression : Bool) (inactiveYears : Nat) (privatePerson : Bool) (statuteDissolution : Bool) (foundationCeasedAdjudicated : Bool) : Bool :=
  (lawfulSuppression || (decide (inactiveYears ≥ 100)) || (privatePerson && (statuteDissolution || foundationCeasedAdjudicated)))

/-- §2: surviving sole member exercises aggregate rights. -/
def lastMemberExercise (survivingMembers : Nat) (collegial : Bool) (notCeasedUnderStatutes : Bool) : Bool :=
  ((decide (survivingMembers = 1)) && collegial && notCeasedUnderStatutes)

/-- §1: default nature, not absence of statutory extinction routes. -/
def perpetuityByNature (juridicPerson : Bool) : Bool :=
  juridicPerson

end CanonLaw.BookI.Canon120
