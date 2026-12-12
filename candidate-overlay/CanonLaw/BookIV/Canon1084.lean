import Std

namespace CanonLaw.BookIV.Canon1084

/- Canon 1084: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: natural-law invalidating impediment; sterility distinct. -/
def impotenceInvalidity (antecedent : Bool) (perpetual : Bool) (intercourseImpotence : Bool) : Bool :=
  (antecedent && perpetual && intercourseImpotence)

/-- Sufficient local test: fixing intercourseImpotence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem impotenceInvalidity_blocked (antecedent : Bool) (perpetual : Bool) :
    impotenceInvalidity antecedent perpetual false = false := by
  cases antecedent <;> cases perpetual <;> decide

/-- p2: No prevention or nullity declaration on this doubtful ground. -/
def doubtfulImpotenceNoNullityGround (impotenceDoubtPersists : Bool) : Bool :=
  impotenceDoubtPersists

/-- p3: Sterility alone does not bar or nullify. -/
def sterilityAloneNoNullityGround (sterility : Bool) (fraudGround1098 : Bool) : Bool :=
  (sterility && (!fraudGround1098))

/-- Sufficient local test: fixing fraudGround1098 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sterilityAloneNoNullityGround_blocked (sterility : Bool) :
    sterilityAloneNoNullityGround sterility true = false := by
  cases sterility <;> decide

end CanonLaw.BookIV.Canon1084
