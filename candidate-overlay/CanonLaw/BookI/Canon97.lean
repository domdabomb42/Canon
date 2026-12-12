import Std

namespace CanonLaw.BookI.Canon97

/- Canon 97: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: completed years, not chronological calculation. -/
def major (years : Nat) : Bool :=
  (decide (years ≥ 18))

/-- §1: below majority. -/
def minor (years : Nat) : Bool :=
  (decide (years < 18))

/-- §2: infant age category; c.99 assimilation is not actual age. -/
def infant (years : Nat) : Bool :=
  (decide (years < 7))

/-- §2: legal deemed status of infant, not empirical lack of reason. -/
def presumeNonSelfResponsible (years : Nat) : Bool :=
  (decide (years < 7))

/-- §2: presumption within minor context; extension to adults not decided here. -/
def reasonPresumedForMinor (years : Nat) : Bool :=
  ((decide (years ≥ 7)) && (decide (years < 18)))

/-- §2: infant status deemed not self-responsible, not a mere rebuttable empirical presumption. -/
def nonSelfResponsibleByAge (completedYears : Nat) : Bool :=
  (decide (completedYears < 7))

end CanonLaw.BookI.Canon97
