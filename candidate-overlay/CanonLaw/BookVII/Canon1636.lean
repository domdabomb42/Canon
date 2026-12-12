import Std

namespace CanonLaw.BookVII.Canon1636

/- Canon 1636: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: renunciation route. -/
def officialAppealRenunciationGate (officialAppeal : Bool) (appellatePromoterOrDefender : Bool) (noContraryLaw : Bool) : Bool :=
  (officialAppeal && appellatePromoterOrDefender && noContraryLaw)

/-- Sufficient local test: fixing noContraryLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem officialAppealRenunciationGate_blocked (officialAppeal : Bool) (appellatePromoterOrDefender : Bool) :
    officialAppealRenunciationGate officialAppeal appellatePromoterOrDefender false = false := by
  cases officialAppeal <;> cases appellatePromoterOrDefender <;> decide

/-- p1: Appeal renunciation with 1525 effects, procedural validity rules separately. -/
def appellantRenunciationPermission (appellant : Bool) : Bool :=
  appellant

end CanonLaw.BookVII.Canon1636
