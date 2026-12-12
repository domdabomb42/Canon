import Std

namespace CanonLaw.BookII.Canon264

/- Canon 264: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: subject to seminary tax if imposed; proportionality and other conditions separate. -/
def taxSubjectGate (ecclesiasticalJuridicPerson : Bool) (seatInDiocese : Bool) (almsAlone : Bool) (commonGoodCollege : Bool) : Bool :=
  (ecclesiasticalJuridicPerson && seatInDiocese && (!almsAlone) && (!commonGoodCollege))

/-- Sufficient local test: fixing commonGoodCollege = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem taxSubjectGate_blocked (ecclesiasticalJuridicPerson : Bool) (seatInDiocese : Bool) (almsAlone : Bool) :
    taxSubjectGate ecclesiasticalJuridicPerson seatInDiocese almsAlone true = false := by
  cases ecclesiasticalJuridicPerson <;> cases seatInDiocese <;> cases almsAlone <;> decide

/-- [p1] Power to impose tax distinct from actual enactment. -/
def seminaryTaxCompetence (bishop : Bool) (ownDiocese : Bool) (seminaryNeeds : Bool) : Bool :=
  (bishop && ownDiocese && seminaryNeeds)

/-- Sufficient local test: fixing seminaryNeeds = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem seminaryTaxCompetence_blocked (bishop : Bool) (ownDiocese : Bool) :
    seminaryTaxCompetence bishop ownDiocese false = false := by
  cases bishop <;> cases ownDiocese <;> decide

/-- [p2] All three constraints on assessment. -/
def seminaryTaxFormGate (general : Bool) (proportionalToRevenue : Bool) (basedOnSeminaryNeeds : Bool) : Bool :=
  (general && proportionalToRevenue && basedOnSeminaryNeeds)

/-- Sufficient local test: fixing basedOnSeminaryNeeds = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem seminaryTaxFormGate_blocked (general : Bool) (proportionalToRevenue : Bool) :
    seminaryTaxFormGate general proportionalToRevenue false = false := by
  cases general <;> cases proportionalToRevenue <;> decide

end CanonLaw.BookII.Canon264
