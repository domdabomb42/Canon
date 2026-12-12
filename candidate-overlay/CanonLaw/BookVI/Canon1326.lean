import Std

namespace CanonLaw.BookVI.Canon1326

/- Canon 1326: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: aggravating conditions convert discretionary to obligatory penalty. -/
def discretionaryBecomesMandatory (statutoryAggravatingCircumstance : Bool) (discretionaryPenalty : Bool) : Bool :=
  (statutoryAggravatingCircumstance && discretionaryPenalty)

/-- Sufficient local test: fixing discretionaryPenalty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem discretionaryBecomesMandatory_blocked (statutoryAggravatingCircumstance : Bool) :
    discretionaryBecomesMandatory statutoryAggravatingCircumstance false = false := by
  cases statutoryAggravatingCircumstance <;> decide

/-- §1 n.1: persistence plus prudential inference. -/
def persistentOffenderAggravation (afterCondemnationOrDeclaration : Bool) (persistentOffence : Bool) (obstinateIllWillPrudentlyInferred : Bool) : Bool :=
  (afterCondemnationOrDeclaration && persistentOffence && obstinateIllWillPrudentlyInferred)

/-- Sufficient local test: fixing obstinateIllWillPrudentlyInferred = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem persistentOffenderAggravation_blocked (afterCondemnationOrDeclaration : Bool) (persistentOffence : Bool) :
    persistentOffenderAggravation afterCondemnationOrDeclaration persistentOffence false = false := by
  cases afterCondemnationOrDeclaration <;> cases persistentOffence <;> decide

/-- §1 n.2: alternative grounds. -/
def dignityOrAbuseAggravation (positionOfDignity : Bool) (abuseOfAuthorityOrOfficeForOffence : Bool) : Bool :=
  (positionOfDignity || abuseOfAuthorityOrOfficeForOffence)

/-- Sufficient local test: fixing abuseOfAuthorityOrOfficeForOffence = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dignityOrAbuseAggravation_sufficient (positionOfDignity : Bool) :
    dignityOrAbuseAggravation positionOfDignity true = true := by
  cases positionOfDignity <;> decide

/-- §1 n.3: established negligence penalty plus foresight and omission. -/
def foreseenNegligenceAggravation (culpableOffencePenaltyEstablished : Bool) (eventForeseen : Bool) (omittedOrdinaryPrecautions : Bool) : Bool :=
  (culpableOffencePenaltyEstablished && eventForeseen && omittedOrdinaryPrecautions)

/-- Sufficient local test: fixing omittedOrdinaryPrecautions = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem foreseenNegligenceAggravation_blocked (culpableOffencePenaltyEstablished : Bool) (eventForeseen : Bool) :
    foreseenNegligenceAggravation culpableOffencePenaltyEstablished eventForeseen false = false := by
  cases culpableOffencePenaltyEstablished <;> cases eventForeseen <;> decide

/-- §1 n.4: distinguishes deliberately induced state from ordinary culpable disturbance. -/
def deliberateDisturbanceAggravation (disturbanceDeliberatelySoughtForOffenceOrExcuse : Bool) (deliberatelyStimulatedOrNourishedPassion : Bool) : Bool :=
  (disturbanceDeliberatelySoughtForOffenceOrExcuse || deliberatelyStimulatedOrNourishedPassion)

/-- Sufficient local test: fixing deliberatelyStimulatedOrNourishedPassion = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deliberateDisturbanceAggravation_sufficient (disturbanceDeliberatelySoughtForOffenceOrExcuse : Bool) :
    deliberateDisturbanceAggravation disturbanceDeliberatelySoughtForOffenceOrExcuse true = true := by
  cases disturbanceDeliberatelySoughtForOffenceOrExcuse <;> decide

/-- §1: more serious punishment required if otherwise punishable; no penalty amount inferred. -/
def aggravationDuty (statutoryAggravatingCircumstance : Bool) : Bool :=
  statutoryAggravatingCircumstance

/-- §2: discretionary addition, not proof of actual automatic incurrence. -/
def additionalPenaltyOrPenanceGate (statutoryAggravatingCircumstance : Bool) (automaticPenaltyConstituted : Bool) : Bool :=
  (statutoryAggravatingCircumstance && automaticPenaltyConstituted)

/-- Sufficient local test: fixing automaticPenaltyConstituted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalPenaltyOrPenanceGate_blocked (statutoryAggravatingCircumstance : Bool) :
    additionalPenaltyOrPenanceGate statutoryAggravatingCircumstance false = false := by
  cases statutoryAggravatingCircumstance <;> decide

end CanonLaw.BookVI.Canon1326
