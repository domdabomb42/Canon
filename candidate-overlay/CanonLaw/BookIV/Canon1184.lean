import Std

namespace CanonLaw.BookIV.Canon1184

/- Canon 1184: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: exclusion grounds; doubts go to ordinary. -/
def funeralExclusionGate (notoriousApostateHereticSchismatic : Bool) (antiChristianCremation : Bool) (manifestSinnerPublicScandal : Bool) (noSignsRepentance : Bool) : Bool :=
  (noSignsRepentance && (notoriousApostateHereticSchismatic || antiChristianCremation || manifestSinnerPublicScandal))

/-- Sufficient local test: fixing noSignsRepentance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem funeralExclusionGate_blocked (notoriousApostateHereticSchismatic : Bool) (antiChristianCremation : Bool) (manifestSinnerPublicScandal : Bool) :
    funeralExclusionGate notoriousApostateHereticSchismatic antiChristianCremation manifestSinnerPublicScandal false = false := by
  cases notoriousApostateHereticSchismatic <;> cases antiChristianCremation <;> cases manifestSinnerPublicScandal <;> decide

/-- Sufficient local test: fixing manifestSinnerPublicScandal = true, noSignsRepentance = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem funeralExclusionGate_sufficient (notoriousApostateHereticSchismatic : Bool) (antiChristianCremation : Bool) :
    funeralExclusionGate notoriousApostateHereticSchismatic antiChristianCremation true true = true := by
  cases notoriousApostateHereticSchismatic <;> cases antiChristianCremation <;> decide

/-- p1i1: First exclusion category. -/
def notoriousApostasyFuneralExclusion (notoriousApostateHereticOrSchismatic : Bool) (repentanceSigns : Bool) : Bool :=
  (notoriousApostateHereticOrSchismatic && (!repentanceSigns))

/-- Sufficient local test: fixing repentanceSigns = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem notoriousApostasyFuneralExclusion_blocked (notoriousApostateHereticOrSchismatic : Bool) :
    notoriousApostasyFuneralExclusion notoriousApostateHereticOrSchismatic true = false := by
  cases notoriousApostateHereticOrSchismatic <;> decide

/-- p1i2: Second exclusion category. -/
def contraryCremationFuneralExclusion (cremationChosenContraryFaith : Bool) (repentanceSigns : Bool) : Bool :=
  (cremationChosenContraryFaith && (!repentanceSigns))

/-- Sufficient local test: fixing repentanceSigns = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem contraryCremationFuneralExclusion_blocked (cremationChosenContraryFaith : Bool) :
    contraryCremationFuneralExclusion cremationChosenContraryFaith true = false := by
  cases cremationChosenContraryFaith <;> decide

/-- p1i3: Third exclusion category. -/
def publicScandalFuneralExclusion (manifestSinner : Bool) (funeralWouldCausePublicScandal : Bool) (repentanceSigns : Bool) : Bool :=
  (manifestSinner && funeralWouldCausePublicScandal && (!repentanceSigns))

/-- Sufficient local test: fixing repentanceSigns = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicScandalFuneralExclusion_blocked (manifestSinner : Bool) (funeralWouldCausePublicScandal : Bool) :
    publicScandalFuneralExclusion manifestSinner funeralWouldCausePublicScandal true = false := by
  cases manifestSinner <;> cases funeralWouldCausePublicScandal <;> decide

/-- p2: Consult local ordinary and follow judgment. -/
def funeralDoubtConsultationDuty (doubtAboutExclusion : Bool) : Bool :=
  doubtAboutExclusion

end CanonLaw.BookIV.Canon1184
