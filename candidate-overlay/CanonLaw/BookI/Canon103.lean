import Std

namespace CanonLaw.BookI.Canon103

/- Canon 103: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Special domicile based on assignment, not five-year wait. -/
def attachedHouseDomicile (religiousOrSocietyMember : Bool) (attachedHouseHere : Bool) : Bool :=
  (religiousOrSocietyMember && attachedHouseHere)

/-- Sufficient local test: fixing attachedHouseHere = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem attachedHouseDomicile_blocked (religiousOrSocietyMember : Bool) :
    attachedHouseDomicile religiousOrSocietyMember false = false := by
  cases religiousOrSocietyMember <;> decide

/-- Quasi-domicile at residence meeting c.102 §2. -/
def residingHouseQuasi (religiousOrSocietyMember : Bool) (houseResidence : Bool) (qualifies102p2 : Bool) : Bool :=
  (religiousOrSocietyMember && houseResidence && qualifies102p2)

/-- Sufficient local test: fixing qualifies102p2 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residingHouseQuasi_blocked (religiousOrSocietyMember : Bool) (houseResidence : Bool) :
    residingHouseQuasi religiousOrSocietyMember houseResidence false = false := by
  cases religiousOrSocietyMember <;> cases houseResidence <;> decide

end CanonLaw.BookI.Canon103
