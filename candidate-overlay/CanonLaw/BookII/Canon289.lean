import Std

namespace CanonLaw.BookII.Canon289

/- Canon 289: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: volunteering for military service requires permission. -/
def militaryVolunteerBar (clericOrOrdersCandidate : Bool) (volunteers : Bool) (ordinaryPermission : Bool) : Bool :=
  (clericOrOrdersCandidate && volunteers && (!ordinaryPermission))

/-- Sufficient local test: fixing ordinaryPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem militaryVolunteerBar_blocked (clericOrOrdersCandidate : Bool) (volunteers : Bool) :
    militaryVolunteerBar clericOrOrdersCandidate volunteers true = false := by
  cases clericOrOrdersCandidate <;> cases volunteers <;> decide

/-- [p2] Use available exemption unless ordinary directs otherwise. -/
def civilExemptionUseDuty (cleric : Bool) (grantedExemption : Bool) (ordinaryDecidesOtherwise : Bool) : Bool :=
  (cleric && grantedExemption && (!ordinaryDecidesOtherwise))

/-- Sufficient local test: fixing ordinaryDecidesOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilExemptionUseDuty_blocked (cleric : Bool) (grantedExemption : Bool) :
    civilExemptionUseDuty cleric grantedExemption true = false := by
  cases cleric <;> cases grantedExemption <;> decide

end CanonLaw.BookII.Canon289
