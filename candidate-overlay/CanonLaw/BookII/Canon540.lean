import Std

namespace CanonLaw.BookII.Canon540

/- Canon 540: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: constraint. -/
def administratorHarmProhibited (parochialAdministrator : Bool) (harmsPastorRights : Bool) (harmsParishGoods : Bool) : Bool :=
  (parochialAdministrator && (harmsPastorRights || harmsParishGoods))

/-- Sufficient local test: fixing parochialAdministrator = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorHarmProhibited_blocked (harmsPastorRights : Bool) (harmsParishGoods : Bool) :
    administratorHarmProhibited false harmsPastorRights harmsParishGoods = false := by
  cases harmsPastorRights <;> cases harmsParishGoods <;> decide

/-- Sufficient local test: fixing parochialAdministrator = true, harmsParishGoods = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorHarmProhibited_sufficient (harmsPastorRights : Bool) :
    administratorHarmProhibited true harmsPastorRights true = true := by
  cases harmsPastorRights <;> decide

/-- [p1] Same duties and rights as pastor, subject to bishop's provision. -/
def parochialAdministratorDefaultPowers (parochialAdministrator : Bool) (bishopOtherwise : Bool) : Bool :=
  (parochialAdministrator && (!bishopOtherwise))

/-- Sufficient local test: fixing bishopOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parochialAdministratorDefaultPowers_blocked (parochialAdministrator : Bool) :
    parochialAdministratorDefaultPowers parochialAdministrator true = false := by
  cases parochialAdministrator <;> decide

/-- [p3] Render account to pastor. -/
def administratorAccountDuty (parochialAdministrator : Bool) (termEnded : Bool) : Bool :=
  (parochialAdministrator && termEnded)

/-- Sufficient local test: fixing termEnded = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorAccountDuty_blocked (parochialAdministrator : Bool) :
    administratorAccountDuty parochialAdministrator false = false := by
  cases parochialAdministrator <;> decide

end CanonLaw.BookII.Canon540
