import Std

namespace CanonLaw.BookII.Canon227

/- Canon 227: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Prohibition on claiming personal opinion as Church doctrine in opinion matters. -/
def doctrineMisrepresentationBar (layFaithful : Bool) (opinionMatter : Bool) (presentsOwnOpinionAsChurchDoctrine : Bool) : Bool :=
  (layFaithful && opinionMatter && presentsOwnOpinionAsChurchDoctrine)

/-- Sufficient local test: fixing presentsOwnOpinionAsChurchDoctrine = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem doctrineMisrepresentationBar_blocked (layFaithful : Bool) (opinionMatter : Bool) :
    doctrineMisrepresentationBar layFaithful opinionMatter false = false := by
  cases layFaithful <;> cases opinionMatter <;> decide

/-- Right to ordinary civic freedom; not license to disregard doctrine. -/
def civicFreedomRight (layFaithful : Bool) (ordinaryCivicFreedom : Bool) : Bool :=
  (layFaithful && ordinaryCivicFreedom)

/-- Sufficient local test: fixing ordinaryCivicFreedom = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civicFreedomRight_blocked (layFaithful : Bool) :
    civicFreedomRight layFaithful false = false := by
  cases layFaithful <;> decide

/-- Gospel orientation and attention to magisterium in exercising civic freedom. -/
def civicExerciseDuty (layFaithful : Bool) (exercisesCivicFreedom : Bool) : Bool :=
  (layFaithful && exercisesCivicFreedom)

/-- Sufficient local test: fixing exercisesCivicFreedom = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civicExerciseDuty_blocked (layFaithful : Bool) :
    civicExerciseDuty layFaithful false = false := by
  cases layFaithful <;> decide

end CanonLaw.BookII.Canon227
