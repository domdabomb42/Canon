import Std

namespace CanonLaw.BookI.Canon118

/- Canon 118: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Public and private representation routes; law competence includes universal or particular law. -/
def representativeAuthority (publicPerson : Bool) (lawCompetence : Bool) (statuteCompetence : Bool) : Bool :=
  (statuteCompetence || (publicPerson && lawCompetence))

/-- Sufficient local test: fixing lawCompetence = false, statuteCompetence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem representativeAuthority_blocked (publicPerson : Bool) :
    representativeAuthority publicPerson false false = false := by
  cases publicPerson <;> decide

/-- Sufficient local test: fixing statuteCompetence = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem representativeAuthority_sufficient (publicPerson : Bool) (lawCompetence : Bool) :
    representativeAuthority publicPerson lawCompetence true = true := by
  cases publicPerson <;> cases lawCompetence <;> decide

end CanonLaw.BookI.Canon118
