import Std

namespace CanonLaw.BookVII.Canon1512

/- Canon 1512: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 4: prescription interrupted. -/
def prescriptionInterruption (legitimateCitationOrAppearance : Bool) (noContraryProvision : Bool) : Bool :=
  (legitimateCitationOrAppearance && noContraryProvision)

/-- Sufficient local test: fixing noContraryProvision = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem prescriptionInterruption_blocked (legitimateCitationOrAppearance : Bool) :
    prescriptionInterruption legitimateCitationOrAppearance false = false := by
  cases legitimateCitationOrAppearance <;> decide

/-- maini1: Matter ceases to be untouched. -/
def citationEndsResIntegra (legitimateCitation : Bool) (partiesAppear : Bool) : Bool :=
  (legitimateCitation || partiesAppear)

/-- Sufficient local test: fixing partiesAppear = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem citationEndsResIntegra_sufficient (legitimateCitation : Bool) :
    citationEndsResIntegra legitimateCitation true = true := by
  cases legitimateCitation <;> decide

/-- maini2: Case becomes proper to competent tribunal. -/
def citationFixesForum (legitimateCitation : Bool) (partiesAppear : Bool) (otherwiseCompetentForum : Bool) : Bool :=
  ((legitimateCitation || partiesAppear) && otherwiseCompetentForum)

/-- Sufficient local test: fixing otherwiseCompetentForum = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem citationFixesForum_blocked (legitimateCitation : Bool) (partiesAppear : Bool) :
    citationFixesForum legitimateCitation partiesAppear false = false := by
  cases legitimateCitation <;> cases partiesAppear <;> decide

/-- Sufficient local test: fixing partiesAppear = true, otherwiseCompetentForum = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem citationFixesForum_sufficient (legitimateCitation : Bool) :
    citationFixesForum legitimateCitation true true = true := by
  cases legitimateCitation <;> decide

/-- maini3: Delegated jurisdiction survives expiration of delegator authority. -/
def citationFixesDelegatedJurisdiction (legitimateCitation : Bool) (partiesAppear : Bool) (delegatedJudge : Bool) : Bool :=
  ((legitimateCitation || partiesAppear) && delegatedJudge)

/-- Sufficient local test: fixing delegatedJudge = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem citationFixesDelegatedJurisdiction_blocked (legitimateCitation : Bool) (partiesAppear : Bool) :
    citationFixesDelegatedJurisdiction legitimateCitation partiesAppear false = false := by
  cases legitimateCitation <;> cases partiesAppear <;> decide

/-- Sufficient local test: fixing partiesAppear = true, delegatedJudge = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem citationFixesDelegatedJurisdiction_sufficient (legitimateCitation : Bool) :
    citationFixesDelegatedJurisdiction legitimateCitation true true = true := by
  cases legitimateCitation <;> decide

/-- maini4: Interruption subject to exception. -/
def citationPrescriptionInterruption (legitimateCitation : Bool) (partiesAppear : Bool) (otherwiseProvided : Bool) : Bool :=
  ((legitimateCitation || partiesAppear) && (!otherwiseProvided))

/-- Sufficient local test: fixing otherwiseProvided = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem citationPrescriptionInterruption_blocked (legitimateCitation : Bool) (partiesAppear : Bool) :
    citationPrescriptionInterruption legitimateCitation partiesAppear true = false := by
  cases legitimateCitation <;> cases partiesAppear <;> decide

/-- Sufficient local test: fixing partiesAppear = true, otherwiseProvided = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem citationPrescriptionInterruption_sufficient (legitimateCitation : Bool) :
    citationPrescriptionInterruption legitimateCitation true false = true := by
  cases legitimateCitation <;> decide

/-- maini5: Pending litigation and nonalteration consequence. -/
def citationPendenceAndNonAlteration (legitimateCitation : Bool) (partiesAppear : Bool) : Bool :=
  (legitimateCitation || partiesAppear)

/-- Sufficient local test: fixing partiesAppear = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem citationPendenceAndNonAlteration_sufficient (legitimateCitation : Bool) :
    citationPendenceAndNonAlteration legitimateCitation true = true := by
  cases legitimateCitation <;> decide

end CanonLaw.BookVII.Canon1512
