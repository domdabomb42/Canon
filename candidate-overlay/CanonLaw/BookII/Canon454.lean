import Std

namespace CanonLaw.BookII.Canon454

/- Canon 454: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: reserved vote in statute formulation/amendment. -/
def statuteDeliberativeVote (diocesanOrEquivalent : Bool) (coadjutor : Bool) : Bool :=
  (diocesanOrEquivalent || coadjutor)

/-- Sufficient local test: fixing coadjutor = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem statuteDeliberativeVote_sufficient (diocesanOrEquivalent : Bool) :
    statuteDeliberativeVote diocesanOrEquivalent true = true := by
  cases diocesanOrEquivalent <;> decide

/-- [p1] Deliberative vote by law; other voting members depend on statutes. -/
def conferenceOrdinaryDeliberativeVote (diocesanOrEquivalentOrCoadjutorBishop : Bool) : Bool :=
  diocesanOrEquivalentOrCoadjutorBishop

end CanonLaw.BookII.Canon454
