import Std

namespace CanonLaw.BookIV.Canon1244

/- Canon 1244: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1244-1253_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: special local feast/penance day competence. -/
def diocesanSpecialDayGate (diocesanBishop : Bool) (individualInstance : Bool) : Bool :=
  (diocesanBishop && individualInstance)

/-- Sufficient local test: fixing individualInstance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanSpecialDayGate_blocked (diocesanBishop : Bool) :
    diocesanSpecialDayGate diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- p1: Universal day competence and narrow conference exception. -/
def universalSacredDayCompetence (supremeAuthority : Bool) (conferenceException1246p2 : Bool) : Bool :=
  (supremeAuthority || conferenceException1246p2)

/-- Sufficient local test: fixing conferenceException1246p2 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universalSacredDayCompetence_sufficient (supremeAuthority : Bool) :
    universalSacredDayCompetence supremeAuthority true = true := by
  cases supremeAuthority <;> decide

end CanonLaw.BookIV.Canon1244
