import Std

namespace CanonLaw.BookI.Canon76

/- Canon 76: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: particular favor for certain physical or juridic persons. -/
def privilegeClassification (particularAct : Bool) (benefitCertainPersons : Bool) : Bool :=
  (particularAct && benefitCertainPersons)

/-- Sufficient local test: fixing benefitCertainPersons = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privilegeClassification_blocked (particularAct : Bool) :
    privilegeClassification particularAct false = false := by
  cases particularAct <;> decide

/-- §1: privilege grant authority distinct from generic executive authority. -/
def issuerAuthorized (legislator : Bool) (executive : Bool) (delegatedByLegislator : Bool) : Bool :=
  (legislator || (executive && delegatedByLegislator))

/-- Sufficient local test: fixing legislator = false, delegatedByLegislator = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem issuerAuthorized_blocked (executive : Bool) :
    issuerAuthorized false executive false = false := by
  cases executive <;> decide

/-- Sufficient local test: fixing legislator = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem issuerAuthorized_sufficient (executive : Bool) (delegatedByLegislator : Bool) :
    issuerAuthorized true executive delegatedByLegislator = true := by
  cases executive <;> cases delegatedByLegislator <;> decide

/-- §2: possession presumption, not proven historical grant. -/
def grantPresumed (centenary : Bool) (immemorial : Bool) : Bool :=
  (centenary || immemorial)

/-- Sufficient local test: fixing immemorial = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem grantPresumed_sufficient (centenary : Bool) :
    grantPresumed centenary true = true := by
  cases centenary <;> decide

/-- §2: presumption of grant only; actual grant remains independent evidence. -/
def presumptionNotActualGrant (centenary : Bool) (immemorial : Bool) : Bool :=
  (centenary || immemorial)

/-- Sufficient local test: fixing immemorial = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presumptionNotActualGrant_sufficient (centenary : Bool) :
    presumptionNotActualGrant centenary true = true := by
  cases centenary <;> decide

end CanonLaw.BookI.Canon76
