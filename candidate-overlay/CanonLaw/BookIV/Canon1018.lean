import Std

namespace CanonLaw.BookIV.Canon1018

/- Canon 1018: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §§1–2: administrator route to dimissorial letters. -/
def administratorLetterGate (diocesanAdministrator : Bool) (consultorsConsent : Bool) (notPreviouslyDenied : Bool) : Bool :=
  (diocesanAdministrator && consultorsConsent && notPreviouslyDenied)

/-- Sufficient local test: fixing notPreviouslyDenied = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorLetterGate_blocked (diocesanAdministrator : Bool) (consultorsConsent : Bool) :
    administratorLetterGate diocesanAdministrator consultorsConsent false = false := by
  cases diocesanAdministrator <;> cases consultorsConsent <;> decide

/-- p1i1: Authority to give dimissorial letters. -/
def properBishopLetterCompetence (properBishop : Bool) : Bool :=
  properBishop

/-- p1i2: Alternative competences. -/
def administratorLetterCompetence (apostolicAdministrator : Bool) (diocesanAdministrator : Bool) (consultorConsent : Bool) (proVicarOrPrefect : Bool) (relevantCouncilConsent : Bool) : Bool :=
  (apostolicAdministrator || (diocesanAdministrator && consultorConsent) || (proVicarOrPrefect && relevantCouncilConsent))

/-- Sufficient local test: fixing apostolicAdministrator = false, consultorConsent = false, relevantCouncilConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorLetterCompetence_blocked (diocesanAdministrator : Bool) (proVicarOrPrefect : Bool) :
    administratorLetterCompetence false diocesanAdministrator false proVicarOrPrefect false = false := by
  cases diocesanAdministrator <;> cases proVicarOrPrefect <;> decide

/-- Sufficient local test: fixing apostolicAdministrator = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorLetterCompetence_sufficient (diocesanAdministrator : Bool) (consultorConsent : Bool) (proVicarOrPrefect : Bool) (relevantCouncilConsent : Bool) :
    administratorLetterCompetence true diocesanAdministrator consultorConsent proVicarOrPrefect relevantCouncilConsent = true := by
  cases diocesanAdministrator <;> cases consultorConsent <;> cases proVicarOrPrefect <;> cases relevantCouncilConsent <;> decide

/-- p2: Do not grant letters to candidate refused admission by predecessor. -/
def administratorDeniedCandidateBar (administrator : Bool) (predecessorDeniedAdmission : Bool) : Bool :=
  (administrator && predecessorDeniedAdmission)

/-- Sufficient local test: fixing predecessorDeniedAdmission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorDeniedCandidateBar_blocked (administrator : Bool) :
    administratorDeniedCandidateBar administrator false = false := by
  cases administrator <;> decide

end CanonLaw.BookIV.Canon1018
