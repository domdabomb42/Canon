import Std

namespace CanonLaw.BookVII.Canon1720

/- Canon 1720: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1717-1731_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Necessary procedural and evidentiary conditions for penal decree, not sufficient overall liability. -/
def extrajudicialDecreeGate (defenseOpportunity : Bool) (properSummonsNeglected : Bool) (proofsAndArgumentsWeighedWithTwoAssessors : Bool) (delictCertain : Bool) (actionNotExtinguished : Bool) (reasonsStated : Bool) (applicablePenalNormsObserved : Bool) : Bool :=
  ((defenseOpportunity || properSummonsNeglected) && proofsAndArgumentsWeighedWithTwoAssessors && delictCertain && actionNotExtinguished && reasonsStated && applicablePenalNormsObserved)

/-- Sufficient local test: fixing applicablePenalNormsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extrajudicialDecreeGate_blocked (defenseOpportunity : Bool) (properSummonsNeglected : Bool) (proofsAndArgumentsWeighedWithTwoAssessors : Bool) (delictCertain : Bool) (actionNotExtinguished : Bool) (reasonsStated : Bool) :
    extrajudicialDecreeGate defenseOpportunity properSummonsNeglected proofsAndArgumentsWeighedWithTwoAssessors delictCertain actionNotExtinguished reasonsStated false = false := by
  cases defenseOpportunity <;> cases properSummonsNeglected <;> cases proofsAndArgumentsWeighedWithTwoAssessors <;> cases delictCertain <;> cases actionNotExtinguished <;> cases reasonsStated <;> decide

/-- maini1: Local safeguard route; no conclusion of guilt. -/
def extrajudicialDefenseGate (accusationAndProofsDisclosed : Bool) (defenseOpportunity : Bool) (properlySummonedNeglectedAppearance : Bool) : Bool :=
  ((accusationAndProofsDisclosed && defenseOpportunity) || properlySummonedNeglectedAppearance)

/-- Sufficient local test: fixing defenseOpportunity = false, properlySummonedNeglectedAppearance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extrajudicialDefenseGate_blocked (accusationAndProofsDisclosed : Bool) :
    extrajudicialDefenseGate accusationAndProofsDisclosed false false = false := by
  cases accusationAndProofsDisclosed <;> decide

/-- Sufficient local test: fixing properlySummonedNeglectedAppearance = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extrajudicialDefenseGate_sufficient (accusationAndProofsDisclosed : Bool) (defenseOpportunity : Bool) :
    extrajudicialDefenseGate accusationAndProofsDisclosed defenseOpportunity true = true := by
  cases accusationAndProofsDisclosed <;> cases defenseOpportunity <;> decide

/-- maini2: Weigh proofs and arguments with two assessors. -/
def extrajudicialAssessorsDuty (extrajudicialProcess : Bool) : Bool :=
  extrajudicialProcess

/-- maini3: Separate requirements for decree. -/
def extrajudicialReasonedDecreeGate (delictCertainlyEstablished : Bool) (criminalActionNotExtinguished : Bool) (norms1342to1350Observed : Bool) (reasonsLawAndFact : Bool) : Bool :=
  (delictCertainlyEstablished && criminalActionNotExtinguished && norms1342to1350Observed && reasonsLawAndFact)

/-- Sufficient local test: fixing reasonsLawAndFact = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extrajudicialReasonedDecreeGate_blocked (delictCertainlyEstablished : Bool) (criminalActionNotExtinguished : Bool) (norms1342to1350Observed : Bool) :
    extrajudicialReasonedDecreeGate delictCertainlyEstablished criminalActionNotExtinguished norms1342to1350Observed false = false := by
  cases delictCertainlyEstablished <;> cases criminalActionNotExtinguished <;> cases norms1342to1350Observed <;> decide

end CanonLaw.BookVII.Canon1720
