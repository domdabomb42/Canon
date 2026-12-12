import Std

namespace CanonLaw.BookIII.Canon824

/- Canon 824: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann822-833_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: default alternatives. -/
def defaultOrdinaryCompetence (authorProperOrdinary : Bool) (placeOfPublicationOrdinary : Bool) (contraryLaw : Bool) : Bool :=
  ((authorProperOrdinary || placeOfPublicationOrdinary) && (!contraryLaw))

/-- Sufficient local test: fixing contraryLaw = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem defaultOrdinaryCompetence_blocked (authorProperOrdinary : Bool) (placeOfPublicationOrdinary : Bool) :
    defaultOrdinaryCompetence authorProperOrdinary placeOfPublicationOrdinary true = false := by
  cases authorProperOrdinary <;> cases placeOfPublicationOrdinary <;> decide

/-- Sufficient local test: fixing placeOfPublicationOrdinary = true, contraryLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem defaultOrdinaryCompetence_sufficient (authorProperOrdinary : Bool) :
    defaultOrdinaryCompetence authorProperOrdinary true false = true := by
  cases authorProperOrdinary <;> decide

/-- [p2] Title's book norms extend to publicly distributed writings unless otherwise established. -/
def publicWritingNormScope (writing : Bool) (intendedPublicDistribution : Bool) (contraryProvision : Bool) : Bool :=
  (writing && intendedPublicDistribution && (!contraryProvision))

/-- Sufficient local test: fixing contraryProvision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicWritingNormScope_blocked (writing : Bool) (intendedPublicDistribution : Bool) :
    publicWritingNormScope writing intendedPublicDistribution true = false := by
  cases writing <;> cases intendedPublicDistribution <;> decide

end CanonLaw.BookIII.Canon824
