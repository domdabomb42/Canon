import Std

namespace CanonLaw.BookII.Canon372

/- Canon 372: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: exception to territorial norm. -/
def overlappingTerritorialChurchGate (supremeAuthority : Bool) (advantageousJudgment : Bool) (conferencesHeard : Bool) (qualifyingDistinction : Bool) : Bool :=
  (supremeAuthority && advantageousJudgment && conferencesHeard && qualifyingDistinction)

/-- Sufficient local test: fixing qualifyingDistinction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem overlappingTerritorialChurchGate_blocked (supremeAuthority : Bool) (advantageousJudgment : Bool) (conferencesHeard : Bool) :
    overlappingTerritorialChurchGate supremeAuthority advantageousJudgment conferencesHeard false = false := by
  cases supremeAuthority <;> cases advantageousJudgment <;> cases conferencesHeard <;> decide

/-- [p1] Ordinary territorial definition; §2 personal arrangements external. -/
def territorialDioceseDefault (particularChurch : Bool) (noSpecialArrangement : Bool) : Bool :=
  (particularChurch && noSpecialArrangement)

/-- Sufficient local test: fixing noSpecialArrangement = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem territorialDioceseDefault_blocked (particularChurch : Bool) :
    territorialDioceseDefault particularChurch false = false := by
  cases particularChurch <;> decide

end CanonLaw.BookII.Canon372
