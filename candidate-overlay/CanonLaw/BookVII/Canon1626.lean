import Std

namespace CanonLaw.BookVII.Canon1626

/- Canon 1626: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: standing. -/
def nullityComplaintStanding (aggrievedParty : Bool) (promoterOrDefenderWithInterventionRight : Bool) : Bool :=
  (aggrievedParty || promoterOrDefenderWithInterventionRight)

/-- Sufficient local test: fixing promoterOrDefenderWithInterventionRight = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nullityComplaintStanding_sufficient (aggrievedParty : Bool) :
    nullityComplaintStanding aggrievedParty true = true := by
  cases aggrievedParty <;> decide

/-- p2: Power of retraction or emendation. -/
def exOfficioSentenceRetractionGate (nullSentence : Bool) (sameJudge : Bool) (within1623Time : Bool) (joinedAppealComplaint : Bool) (nullityAlreadySanated : Bool) : Bool :=
  (nullSentence && sameJudge && within1623Time && (!joinedAppealComplaint) && (!nullityAlreadySanated))

/-- Sufficient local test: fixing nullityAlreadySanated = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exOfficioSentenceRetractionGate_blocked (nullSentence : Bool) (sameJudge : Bool) (within1623Time : Bool) (joinedAppealComplaint : Bool) :
    exOfficioSentenceRetractionGate nullSentence sameJudge within1623Time joinedAppealComplaint true = false := by
  cases nullSentence <;> cases sameJudge <;> cases within1623Time <;> cases joinedAppealComplaint <;> decide

end CanonLaw.BookVII.Canon1626
