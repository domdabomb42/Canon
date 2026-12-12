import Std

namespace CanonLaw.BookII.Canon658

/- Canon 658: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Proper-law conditions additional. -/
def perpetualProfessionGate (age : Nat) (minimumTemporaryDurationOrAnticipation : Bool) (freeCompetentAdmission : Bool) (councilVote : Bool) (freeExpressProfession : Bool) (legitimateReception : Bool) : Bool :=
  ((decide (age ≥ 21)) && minimumTemporaryDurationOrAnticipation && freeCompetentAdmission && councilVote && freeExpressProfession && legitimateReception)

/-- [maini1] Age minimum for validity. -/
def perpetualProfessionAgeGate (age : Nat) : Bool :=
  (decide (age ≥ 21))

/-- [maini2] At least three years temporary profession unless lawful anticipation under c.657 §3. -/
def perpetualProfessionPriorDurationGate (temporaryYears : Nat) (anticipationLawful : Bool) : Bool :=
  ((decide (temporaryYears ≥ 3)) || anticipationLawful)

end CanonLaw.BookII.Canon658
