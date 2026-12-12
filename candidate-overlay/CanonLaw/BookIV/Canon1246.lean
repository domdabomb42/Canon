import Std

namespace CanonLaw.BookIV.Canon1246

/- Canon 1246: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1244-1253_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: suppress/transfer holy days. -/
def conferenceFeastChangeGate (bishopsConference : Bool) (priorApostolicApproval : Bool) : Bool :=
  (bishopsConference && priorApostolicApproval)

/-- Sufficient local test: fixing priorApostolicApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conferenceFeastChangeGate_blocked (bishopsConference : Bool) :
    conferenceFeastChangeGate bishopsConference false = false := by
  cases bishopsConference <;> decide

/-- p1: Baseline before applicable conference derogation. -/
def universalHolyDayBaseline (sunday : Bool) (listedUniversalFeast : Bool) : Bool :=
  (sunday || listedUniversalFeast)

/-- Sufficient local test: fixing listedUniversalFeast = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universalHolyDayBaseline_sufficient (sunday : Bool) :
    universalHolyDayBaseline sunday true = true := by
  cases sunday <;> decide

end CanonLaw.BookIV.Canon1246
