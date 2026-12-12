import Std

namespace CanonLaw.BookVII.Canon1641

/- Canon 1641: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 1: ordinary res judicata route, other routes separate. -/
def concordantSentenceFinalityGround (twoConcordantSentences : Bool) (sameParties : Bool) (samePetition : Bool) (sameCause : Bool) (notStatusOfPersons : Bool) : Bool :=
  (twoConcordantSentences && sameParties && samePetition && sameCause && notStatusOfPersons)

/-- Sufficient local test: fixing notStatusOfPersons = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem concordantSentenceFinalityGround_blocked (twoConcordantSentences : Bool) (sameParties : Bool) (samePetition : Bool) (sameCause : Bool) :
    concordantSentenceFinalityGround twoConcordantSentences sameParties samePetition sameCause false = false := by
  cases twoConcordantSentences <;> cases sameParties <;> cases samePetition <;> cases sameCause <;> decide

/-- maini2: Finality route subject to status exception. -/
def expiredAppealFinalityGround (notStatusCase : Bool) (noAppealWithinUsefulTime : Bool) : Bool :=
  (notStatusCase && noAppealWithinUsefulTime)

/-- Sufficient local test: fixing noAppealWithinUsefulTime = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expiredAppealFinalityGround_blocked (notStatusCase : Bool) :
    expiredAppealFinalityGround notStatusCase false = false := by
  cases notStatusCase <;> decide

/-- maini3: Finality route subject to status exception. -/
def abatedOrRenouncedAppealFinality (notStatusCase : Bool) (appellateGradeAbatedOrRenounced : Bool) : Bool :=
  (notStatusCase && appellateGradeAbatedOrRenounced)

/-- Sufficient local test: fixing appellateGradeAbatedOrRenounced = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem abatedOrRenouncedAppealFinality_blocked (notStatusCase : Bool) :
    abatedOrRenouncedAppealFinality notStatusCase false = false := by
  cases notStatusCase <;> decide

/-- maini4: Finality route subject to status exception. -/
def nonAppealableSentenceFinality (notStatusCase : Bool) (definitiveSentence : Bool) (noAppealUnder1629 : Bool) : Bool :=
  (notStatusCase && definitiveSentence && noAppealUnder1629)

/-- Sufficient local test: fixing noAppealUnder1629 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonAppealableSentenceFinality_blocked (notStatusCase : Bool) (definitiveSentence : Bool) :
    nonAppealableSentenceFinality notStatusCase definitiveSentence false = false := by
  cases notStatusCase <;> cases definitiveSentence <;> decide

end CanonLaw.BookVII.Canon1641
