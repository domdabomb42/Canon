import Std

namespace CanonLaw.BookII.Canon609

/- Canon 609: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: extra permission for nuns' monastery. -/
def houseErectionGate (competentAuthority : Bool) (priorWrittenBishopConsent : Bool) (nunsMonastery : Bool) (apostolicPermission : Bool) : Bool :=
  (competentAuthority && priorWrittenBishopConsent && ((!nunsMonastery) || apostolicPermission))

/-- Sufficient local test: fixing priorWrittenBishopConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem houseErectionGate_blocked (competentAuthority : Bool) (nunsMonastery : Bool) (apostolicPermission : Bool) :
    houseErectionGate competentAuthority false nunsMonastery apostolicPermission = false := by
  cases competentAuthority <;> cases nunsMonastery <;> cases apostolicPermission <;> decide

/-- Sufficient local test: fixing competentAuthority = true, priorWrittenBishopConsent = true, apostolicPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem houseErectionGate_sufficient (nunsMonastery : Bool) :
    houseErectionGate true true nunsMonastery true = true := by
  cases nunsMonastery <;> decide

/-- [p2] Additional authorization distinct from ordinary house erection. -/
def nunMonasteryErectionExtraGate (nunMonastery : Bool) (apostolicPermission : Bool) : Bool :=
  (nunMonastery && apostolicPermission)

/-- Sufficient local test: fixing apostolicPermission = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nunMonasteryErectionExtraGate_blocked (nunMonastery : Bool) :
    nunMonasteryErectionExtraGate nunMonastery false = false := by
  cases nunMonastery <;> decide

end CanonLaw.BookII.Canon609
