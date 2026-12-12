import Std

namespace CanonLaw.BookIII.Canon826

/- Canon 826: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann822-833_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: reprint requirement. -/
def liturgicalReprintGate (ordinaryAttestsConformity : Bool) : Bool :=
  ordinaryAttestsConformity

/-- [p1] Apply c.838 in addition to reprint rule. -/
def liturgicalBookRuleDuty (liturgicalBook : Bool) : Bool :=
  liturgicalBook

/-- [p3] Public or private use; permission required before publication. -/
def prayerBookPublicationGate (prayerBook : Bool) (forFaithfulUse : Bool) (localOrdinaryPermission : Bool) : Bool :=
  (prayerBook && forFaithfulUse && localOrdinaryPermission)

/-- Sufficient local test: fixing localOrdinaryPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem prayerBookPublicationGate_blocked (prayerBook : Bool) (forFaithfulUse : Bool) :
    prayerBookPublicationGate prayerBook forFaithfulUse false = false := by
  cases prayerBook <;> cases forFaithfulUse <;> decide

end CanonLaw.BookIII.Canon826
