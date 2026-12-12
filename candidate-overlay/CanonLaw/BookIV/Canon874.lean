import Std

namespace CanonLaw.BookIV.Canon874

/- Canon 874: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 item 2: ordinary threshold or applicable diocesan bishop alternative or minister/pastor just-cause exception. -/
def sponsorAgeGate (age : Nat) (defaultAgeApplies : Bool) (bishopAlternativeAgeSatisfied : Bool) (pastorOrMinisterException : Bool) : Bool :=
  ((defaultAgeApplies && (decide (age ≥ 16))) || bishopAlternativeAgeSatisfied || pastorOrMinisterException)

/-- §1 item 5: parent excluded as sponsor. -/
def notParentGate (parentOfCandidate : Bool) : Bool :=
  (!parentOfCandidate)

/-- p1i1: Separate designation and personal qualification requirement. -/
def designationAndIntentionGate (legitimatelyDesignated : Bool) (aptitude : Bool) (intendsRole : Bool) : Bool :=
  (legitimatelyDesignated && aptitude && intendsRole)

/-- Sufficient local test: fixing intendsRole = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem designationAndIntentionGate_blocked (legitimatelyDesignated : Bool) (aptitude : Bool) :
    designationAndIntentionGate legitimatelyDesignated aptitude false = false := by
  cases legitimatelyDesignated <;> cases aptitude <;> decide

/-- p1i3: Separate initiation and way of life condition. -/
def catholicInitiationLifeGate (catholic : Bool) (confirmed : Bool) (eucharistReceived : Bool) (lifeConsistent : Bool) : Bool :=
  (catholic && confirmed && eucharistReceived && lifeConsistent)

/-- Sufficient local test: fixing lifeConsistent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicInitiationLifeGate_blocked (catholic : Bool) (confirmed : Bool) (eucharistReceived : Bool) :
    catholicInitiationLifeGate catholic confirmed eucharistReceived false = false := by
  cases catholic <;> cases confirmed <;> cases eucharistReceived <;> decide

/-- p1i4: Canonical penalty disqualification. -/
def canonicalPenaltySponsorBar (penaltyImposedOrDeclared : Bool) (bindsPerson : Bool) : Bool :=
  (penaltyImposedOrDeclared && bindsPerson)

/-- Sufficient local test: fixing bindsPerson = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem canonicalPenaltySponsorBar_blocked (penaltyImposedOrDeclared : Bool) :
    canonicalPenaltySponsorBar penaltyImposedOrDeclared false = false := by
  cases penaltyImposedOrDeclared <;> decide

/-- p2: Witness role, not sponsor status; separate ecumenical discipline requires review. -/
def nonCatholicWitnessOnlyGate (baptized : Bool) (nonCatholicEcclesialCommunity : Bool) (catholicSponsorPresent : Bool) : Bool :=
  (baptized && nonCatholicEcclesialCommunity && catholicSponsorPresent)

/-- Sufficient local test: fixing catholicSponsorPresent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonCatholicWitnessOnlyGate_blocked (baptized : Bool) (nonCatholicEcclesialCommunity : Bool) :
    nonCatholicWitnessOnlyGate baptized nonCatholicEcclesialCommunity false = false := by
  cases baptized <;> cases nonCatholicEcclesialCommunity <;> decide

end CanonLaw.BookIV.Canon874
