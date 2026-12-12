import Std

namespace CanonLaw.BookVII.Canon1433

/- Canon 1433: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- Invalid acts if missing required official and no cure. -/
def requiredOfficialCitationInvalidity (officialRequired : Bool) (notCited : Bool) (notParticipated : Bool) (notAbleFulfillBeforeSentence : Bool) : Bool :=
  (officialRequired && notCited && notParticipated && notAbleFulfillBeforeSentence)

/-- Sufficient local test: fixing notAbleFulfillBeforeSentence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem requiredOfficialCitationInvalidity_blocked (officialRequired : Bool) (notCited : Bool) (notParticipated : Bool) :
    requiredOfficialCitationInvalidity officialRequired notCited notParticipated false = false := by
  cases officialRequired <;> cases notCited <;> cases notParticipated <;> decide

/-- Cure requires participation or inspection plus opportunity before judgment. -/
def uncitedOfficialActsNull (officialRequired : Bool) (notCited : Bool) (actuallyParticipated : Bool) (inspectedActs : Bool) (ableBeforeSentence : Bool) : Bool :=
  (officialRequired && notCited && (!actuallyParticipated) && (!(inspectedActs && ableBeforeSentence)))

/-- Sufficient local test: fixing actuallyParticipated = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem uncitedOfficialActsNull_blocked (officialRequired : Bool) (notCited : Bool) (inspectedActs : Bool) (ableBeforeSentence : Bool) :
    uncitedOfficialActsNull officialRequired notCited true inspectedActs ableBeforeSentence = false := by
  cases officialRequired <;> cases notCited <;> cases inspectedActs <;> cases ableBeforeSentence <;> decide

end CanonLaw.BookVII.Canon1433
