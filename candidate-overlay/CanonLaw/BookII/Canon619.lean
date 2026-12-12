import Std

namespace CanonLaw.BookII.Canon619

/- Canon 619: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Pastoral duty of care. -/
def sickMemberCareDuty (superior : Bool) (entrustedMember : Bool) (sick : Bool) : Bool :=
  (superior && entrustedMember && sick)

/-- Sufficient local test: fixing sick = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sickMemberCareDuty_blocked (superior : Bool) (entrustedMember : Bool) :
    sickMemberCareDuty superior entrustedMember false = false := by
  cases superior <;> cases entrustedMember <;> decide

/-- Care for religious life, needs, correction, encouragement and patience; sick care is only one duty. -/
def superiorSpiritualCareDuty (superior : Bool) (entrustedMember : Bool) : Bool :=
  (superior && entrustedMember)

/-- Sufficient local test: fixing entrustedMember = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem superiorSpiritualCareDuty_blocked (superior : Bool) :
    superiorSpiritualCareDuty superior false = false := by
  cases superior <;> decide

end CanonLaw.BookII.Canon619
