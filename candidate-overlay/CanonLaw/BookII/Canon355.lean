import Std

namespace CanonLaw.BookII.Canon355

/- Canon 355: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: first in succession of competent ordaining ministers. -/
def deanOrdinationCompetence (cardinalDean : Bool) (electedPopeNeedsConsecration : Bool) : Bool :=
  (cardinalDean && electedPopeNeedsConsecration)

/-- Sufficient local test: fixing electedPopeNeedsConsecration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deanOrdinationCompetence_blocked (cardinalDean : Bool) :
    deanOrdinationCompetence cardinalDean false = false := by
  cases cardinalDean <;> decide

/-- [p2] Announcement of elected pontiff; pallium function separately applicable. -/
def protodeaconAnnouncementFunction (cardinalProtodeacon : Bool) (popeElected : Bool) : Bool :=
  (cardinalProtodeacon && popeElected)

/-- Sufficient local test: fixing popeElected = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem protodeaconAnnouncementFunction_blocked (cardinalProtodeacon : Bool) :
    protodeaconAnnouncementFunction cardinalProtodeacon false = false := by
  cases cardinalProtodeacon <;> decide

end CanonLaw.BookII.Canon355
