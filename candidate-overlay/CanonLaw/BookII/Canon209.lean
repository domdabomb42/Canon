import Std

namespace CanonLaw.BookII.Canon209

/- Canon 209: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: duty to maintain communion; §2 duties to universal and particular church according to law. -/
def communionDuty (faithful : Bool) : Bool :=
  faithful

/-- §2: concrete legally owed duty toward particular Church. -/
def particularChurchDuty (faithful : Bool) (belongsToChurch : Bool) (dutyOwedByLaw : Bool) : Bool :=
  (faithful && belongsToChurch && dutyOwedByLaw)

/-- Sufficient local test: fixing dutyOwedByLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularChurchDuty_blocked (faithful : Bool) (belongsToChurch : Bool) :
    particularChurchDuty faithful belongsToChurch false = false := by
  cases faithful <;> cases belongsToChurch <;> decide

/-- §2: concrete legally owed duty toward universal Church. -/
def universalChurchDuty (faithful : Bool) (dutyOwedByLaw : Bool) : Bool :=
  (faithful && dutyOwedByLaw)

/-- Sufficient local test: fixing dutyOwedByLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universalChurchDuty_blocked (faithful : Bool) :
    universalChurchDuty faithful false = false := by
  cases faithful <;> decide

end CanonLaw.BookII.Canon209
