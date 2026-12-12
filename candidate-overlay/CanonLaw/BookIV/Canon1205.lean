import Std

namespace CanonLaw.BookIV.Canon1205

/- Canon 1205: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Sacred place classification. -/
def sacredPlaceClassification (designatedWorshipOrBurial : Bool) (dedicationOrBlessing : Bool) : Bool :=
  (designatedWorshipOrBurial && dedicationOrBlessing)

/-- Sufficient local test: fixing dedicationOrBlessing = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sacredPlaceClassification_blocked (designatedWorshipOrBurial : Bool) :
    sacredPlaceClassification designatedWorshipOrBurial false = false := by
  cases designatedWorshipOrBurial <;> decide

end CanonLaw.BookIV.Canon1205
