import Std

namespace CanonLaw.BookVII.Canon1680

/- Canon 1680: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §4: appellate tribunal may judge new admitted ground as first instance. -/
def newGroundFirstInstanceTreatment (appealLevel : Bool) (newGroundAdmitted : Bool) : Bool :=
  (appealLevel && newGroundAdmitted)

/-- Sufficient local test: fixing newGroundAdmitted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem newGroundFirstInstanceTreatment_blocked (appealLevel : Bool) :
    newGroundFirstInstanceTreatment appealLevel false = false := by
  cases appealLevel <;> decide

/-- §1: distinct standing to challenge judgment according to general procedure. -/
def nullityComplaintOrAppealRight (aggrievedParty : Bool) (promoterOfJustice : Bool) (defenderOfBond : Bool) : Bool :=
  (aggrievedParty || promoterOfJustice || defenderOfBond)

/-- Sufficient local test: fixing defenderOfBond = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nullityComplaintOrAppealRight_sufficient (aggrievedParty : Bool) (promoterOfJustice : Bool) :
    nullityComplaintOrAppealRight aggrievedParty promoterOfJustice true = true := by
  cases aggrievedParty <;> cases promoterOfJustice <;> decide

/-- §2: confirmation by collegiate decree, not briefer-process appeal rule. -/
def manifestDilatoryOrdinaryAppealConfirmationGate (appealTermsElapsed : Bool) (actsReceived : Bool) (collegeConstituted : Bool) (bondDefenderDesignated : Bool) (partyObservationTermElapsed : Bool) (appealManifestlyDilatory : Bool) : Bool :=
  (appealTermsElapsed && actsReceived && collegeConstituted && bondDefenderDesignated && partyObservationTermElapsed && appealManifestlyDilatory)

/-- Sufficient local test: fixing appealManifestlyDilatory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem manifestDilatoryOrdinaryAppealConfirmationGate_blocked (appealTermsElapsed : Bool) (actsReceived : Bool) (collegeConstituted : Bool) (bondDefenderDesignated : Bool) (partyObservationTermElapsed : Bool) :
    manifestDilatoryOrdinaryAppealConfirmationGate appealTermsElapsed actsReceived collegeConstituted bondDefenderDesignated partyObservationTermElapsed false = false := by
  cases appealTermsElapsed <;> cases actsReceived <;> cases collegeConstituted <;> cases bondDefenderDesignated <;> cases partyObservationTermElapsed <;> decide

/-- §3: proceed analogously to first instance, not automatic confirmation. -/
def admittedOrdinaryAppealProcedure (ordinaryAppealAdmitted : Bool) : Bool :=
  ordinaryAppealAdmitted

end CanonLaw.BookVII.Canon1680
