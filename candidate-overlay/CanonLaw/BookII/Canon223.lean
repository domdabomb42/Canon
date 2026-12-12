import Std

namespace CanonLaw.BookII.Canon223

/- Canon 223: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: qualified power to regulate exercise of rights; not blanket extinction of rights. -/
def rightsRegulationGate (ecclesiasticalAuthority : Bool) (commonGood : Bool) : Bool :=
  (ecclesiasticalAuthority && commonGood)

/-- Sufficient local test: fixing commonGood = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rightsRegulationGate_blocked (ecclesiasticalAuthority : Bool) :
    rightsRegulationGate ecclesiasticalAuthority false = false := by
  cases ecclesiasticalAuthority <;> decide

/-- §1: consider common good, other persons' rights and duties owed to others. -/
def exerciseRightsDuty (faithful : Bool) (exercisingRights : Bool) : Bool :=
  (faithful && exercisingRights)

/-- Sufficient local test: fixing exercisingRights = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exerciseRightsDuty_blocked (faithful : Bool) :
    exerciseRightsDuty faithful false = false := by
  cases faithful <;> decide

end CanonLaw.BookII.Canon223
