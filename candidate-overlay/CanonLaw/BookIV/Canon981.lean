import Std

namespace CanonLaw.BookIV.Canon981

/- Canon 981: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- Impose salutary suitable penance according to sins and condition. -/
def penanceImpositionDuty (confessor : Bool) (penitentAbsolved : Bool) : Bool :=
  (confessor && penitentAbsolved)

/-- Sufficient local test: fixing penitentAbsolved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penanceImpositionDuty_blocked (confessor : Bool) :
    penanceImpositionDuty confessor false = false := by
  cases confessor <;> decide

/-- Impose salutary suitable penance according to sins and penitent condition, not conditional on previous absolution. -/
def suitablePenanceDuty (confessorAdministersPenance : Bool) : Bool :=
  confessorAdministersPenance

/-- Penitent must fulfill penance personally. -/
def personalPenanceFulfillmentDuty (penanceImposed : Bool) : Bool :=
  penanceImposed

end CanonLaw.BookIV.Canon981
