import Std

namespace CanonLaw.BookVII.Canon1518

/- Canon 1518: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 1: suspend pending successor/interested party resumes. -/
def partyChangeSuspension (deathStatusOrOfficeChange : Bool) (caseNotConcluded : Bool) : Bool :=
  (deathStatusOrOfficeChange && caseNotConcluded)

/-- Sufficient local test: fixing caseNotConcluded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem partyChangeSuspension_blocked (deathStatusOrOfficeChange : Bool) :
    partyChangeSuspension deathStatusOrOfficeChange false = false := by
  cases deathStatusOrOfficeChange <;> decide

/-- maini1: Suspend pending resumption. -/
def unconcludedPartyChangeSuspension (deathStatusOrOfficeChange : Bool) (caseNotConcluded : Bool) (successorResumes : Bool) : Bool :=
  (deathStatusOrOfficeChange && caseNotConcluded && (!successorResumes))

/-- Sufficient local test: fixing successorResumes = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unconcludedPartyChangeSuspension_blocked (deathStatusOrOfficeChange : Bool) (caseNotConcluded : Bool) :
    unconcludedPartyChangeSuspension deathStatusOrOfficeChange caseNotConcluded true = false := by
  cases deathStatusOrOfficeChange <;> cases caseNotConcluded <;> decide

/-- maini2: Proceed with further acts. -/
def concludedPartyChangeProceedDuty (deathStatusOrOfficeChange : Bool) (caseConcluded : Bool) (properRepresentativeCited : Bool) : Bool :=
  (deathStatusOrOfficeChange && caseConcluded && properRepresentativeCited)

/-- Sufficient local test: fixing properRepresentativeCited = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem concludedPartyChangeProceedDuty_blocked (deathStatusOrOfficeChange : Bool) (caseConcluded : Bool) :
    concludedPartyChangeProceedDuty deathStatusOrOfficeChange caseConcluded false = false := by
  cases deathStatusOrOfficeChange <;> cases caseConcluded <;> decide

end CanonLaw.BookVII.Canon1518
