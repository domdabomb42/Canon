import Std

namespace CanonLaw.BookVI.Canon1315

/- Canon 1315: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2 item 2: power to add penalties, subject to necessity and other law. -/
def lowerLegislatorAdditionGate (competentInTerritoryOrPersons : Bool) (universalOffence : Bool) : Bool :=
  (competentInTerritoryOrPersons && universalOffence)

/-- Sufficient local test: fixing universalOffence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lowerLegislatorAdditionGate_blocked (competentInTerritoryOrPersons : Bool) :
    lowerLegislatorAdditionGate competentInTerritoryOrPersons false = false := by
  cases competentInTerritoryOrPersons <;> decide

/-- §1: authority may reinforce divine law. -/
def divineLawPenalReinforcementGate (powerToIssuePenalLaw : Bool) (fittingPenalty : Bool) : Bool :=
  (powerToIssuePenalLaw && fittingPenalty)

/-- Sufficient local test: fixing fittingPenalty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem divineLawPenalReinforcementGate_blocked (powerToIssuePenalLaw : Bool) :
    divineLawPenalReinforcementGate powerToIssuePenalLaw false = false := by
  cases powerToIssuePenalLaw <;> decide

/-- §2 n.1: higher law reinforcement within competence. -/
def higherLawPenalReinforcementGate (lowerLegislator : Bool) (competentInTerritoryOrPersons : Bool) (fittingPenalty : Bool) (necessityUnder1317 : Bool) : Bool :=
  (lowerLegislator && competentInTerritoryOrPersons && fittingPenalty && necessityUnder1317)

/-- Sufficient local test: fixing necessityUnder1317 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem higherLawPenalReinforcementGate_blocked (lowerLegislator : Bool) (competentInTerritoryOrPersons : Bool) (fittingPenalty : Bool) :
    higherLawPenalReinforcementGate lowerLegislator competentInTerritoryOrPersons fittingPenalty false = false := by
  cases lowerLegislator <;> cases competentInTerritoryOrPersons <;> cases fittingPenalty <;> decide

/-- §2 n.3: determination or mandatory specification. -/
def indeterminatePenaltySpecificationGate (lowerLegislator : Bool) (competentInTerritoryOrPersons : Bool) (universalIndeterminateOrDiscretionaryPenalty : Bool) (necessityUnder1317 : Bool) : Bool :=
  (lowerLegislator && competentInTerritoryOrPersons && universalIndeterminateOrDiscretionaryPenalty && necessityUnder1317)

/-- Sufficient local test: fixing necessityUnder1317 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem indeterminatePenaltySpecificationGate_blocked (lowerLegislator : Bool) (competentInTerritoryOrPersons : Bool) (universalIndeterminateOrDiscretionaryPenalty : Bool) :
    indeterminatePenaltySpecificationGate lowerLegislator competentInTerritoryOrPersons universalIndeterminateOrDiscretionaryPenalty false = false := by
  cases lowerLegislator <;> cases competentInTerritoryOrPersons <;> cases universalIndeterminateOrDiscretionaryPenalty <;> decide

/-- Legislation may specify sanction or leave prudent determination to judge. -/
def judicialPenaltyDeterminationRoute (lawLeavesDeterminationToJudge : Bool) : Bool :=
  lawLeavesDeterminationToJudge

end CanonLaw.BookVI.Canon1315
