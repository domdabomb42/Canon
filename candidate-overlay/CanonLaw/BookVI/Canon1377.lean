import Std

namespace CanonLaw.BookVI.Canon1377

/- Canon 1377: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: giver offence ground; recipient separate. -/
def briberyOffenceGround (givesOrPromisesBenefit : Bool) (intendedUnlawfulOfficialActOrOmission : Bool) : Bool :=
  (givesOrPromisesBenefit && intendedUnlawfulOfficialActOrOmission)

/-- Sufficient local test: fixing intendedUnlawfulOfficialActOrOmission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem briberyOffenceGround_blocked (givesOrPromisesBenefit : Bool) :
    briberyOffenceGround givesOrPromisesBenefit false = false := by
  cases givesOrPromisesBenefit <;> decide

/-- Recipient sanction and repair distinct from giver. -/
def bribeAcceptanceGround (acceptsBenefitOrPromise : Bool) (forUnlawfulEcclesiasticalActOrOmission : Bool) : Bool :=
  (acceptsBenefitOrPromise && forUnlawfulEcclesiasticalActOrOmission)

/-- Sufficient local test: fixing forUnlawfulEcclesiasticalActOrOmission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bribeAcceptanceGround_blocked (acceptsBenefitOrPromise : Bool) :
    bribeAcceptanceGround acceptsBenefitOrPromise false = false := by
  cases acceptsBenefitOrPromise <;> decide

/-- Fine or other penalty, repair preserved. -/
def improperOfferingRequestGround (exercisesEcclesiasticalOfficeOrFunction : Bool) (requestsExcessOrAdditionalOrPersonalBenefit : Bool) : Bool :=
  (exercisesEcclesiasticalOfficeOrFunction && requestsExcessOrAdditionalOrPersonalBenefit)

/-- Sufficient local test: fixing requestsExcessOrAdditionalOrPersonalBenefit = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem improperOfferingRequestGround_blocked (exercisesEcclesiasticalOfficeOrFunction : Bool) :
    improperOfferingRequestGround exercisesEcclesiasticalOfficeOrFunction false = false := by
  cases exercisesEcclesiasticalOfficeOrFunction <;> decide

end CanonLaw.BookVI.Canon1377
