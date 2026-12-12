import Std

namespace CanonLaw.BookIV.Canon1232

/- Canon 1232: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1205-1243_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: statute approval competence. -/
def diocesanShrineStatuteCompetence (localOrdinary : Bool) (diocesanShrine : Bool) : Bool :=
  (localOrdinary && diocesanShrine)

/-- Sufficient local test: fixing diocesanShrine = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanShrineStatuteCompetence_blocked (localOrdinary : Bool) :
    diocesanShrineStatuteCompetence localOrdinary false = false := by
  cases localOrdinary <;> decide

/-- p1: National shrine statutes. -/
def nationalShrineStatuteCompetence (conference : Bool) (nationalShrine : Bool) : Bool :=
  (conference && nationalShrine)

/-- Sufficient local test: fixing nationalShrine = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nationalShrineStatuteCompetence_blocked (conference : Bool) :
    nationalShrineStatuteCompetence conference false = false := by
  cases conference <;> decide

/-- p1: International shrine statutes reserved. -/
def internationalShrineStatuteCompetence (holySee : Bool) (internationalShrine : Bool) : Bool :=
  (holySee && internationalShrine)

/-- Sufficient local test: fixing internationalShrine = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem internationalShrineStatuteCompetence_blocked (holySee : Bool) :
    internationalShrineStatuteCompetence holySee false = false := by
  cases holySee <;> decide

/-- p2: Required content categories. -/
def shrineStatuteContentsGate (purpose : Bool) (rectorAuthority : Bool) (goodsOwnership : Bool) (goodsAdministration : Bool) : Bool :=
  (purpose && rectorAuthority && goodsOwnership && goodsAdministration)

/-- Sufficient local test: fixing goodsAdministration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem shrineStatuteContentsGate_blocked (purpose : Bool) (rectorAuthority : Bool) (goodsOwnership : Bool) :
    shrineStatuteContentsGate purpose rectorAuthority goodsOwnership false = false := by
  cases purpose <;> cases rectorAuthority <;> cases goodsOwnership <;> decide

end CanonLaw.BookIV.Canon1232
