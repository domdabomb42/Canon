import Std

namespace CanonLaw.BookVII.Canon1689

/- Canon 1689: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: mandatory appeal when relevant certainty absent. -/
def bondDefenderAppealDuty (documentaryNullitySentence : Bool) (prudentDoubtAboutRelevantGroundOrDispensation : Bool) : Bool :=
  (documentaryNullitySentence && prudentDoubtAboutRelevantGroundOrDispensation)

/-- Sufficient local test: fixing prudentDoubtAboutRelevantGroundOrDispensation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bondDefenderAppealDuty_blocked (documentaryNullitySentence : Bool) :
    bondDefenderAppealDuty documentaryNullitySentence false = false := by
  cases documentaryNullitySentence <;> decide

/-- §2: party appeal right distinct from defender's duty. -/
def aggrievedPartyDocumentaryAppealRight (aggrievedParty : Bool) (documentaryJudgment : Bool) : Bool :=
  (aggrievedParty && documentaryJudgment)

/-- Sufficient local test: fixing documentaryJudgment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem aggrievedPartyDocumentaryAppealRight_blocked (aggrievedParty : Bool) :
    aggrievedPartyDocumentaryAppealRight aggrievedParty false = false := by
  cases aggrievedParty <;> decide

end CanonLaw.BookVII.Canon1689
