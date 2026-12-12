import Std

namespace CanonLaw.BookI.Canon12

/- Canon 12: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann7-22_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: universal law's personal and territorial gate. -/
def universalBindingGate (addressee : Bool) (presentWhereNotInForce : Bool) : Bool :=
  (addressee && (!presentWhereNotInForce))

/-- Sufficient local test: fixing presentWhereNotInForce = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universalBindingGate_blocked (addressee : Bool) :
    universalBindingGate addressee true = false := by
  cases addressee <;> decide

/-- §3: subject to Canon 13; Latin requires addressee AND residence connection AND presence. -/
def territorialBindingGate (addressee : Bool) (domicile : Bool) (quasiDomicile : Bool) (present : Bool) : Bool :=
  (addressee && (domicile || quasiDomicile) && present)

/-- Sufficient local test: fixing present = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem territorialBindingGate_blocked (addressee : Bool) (domicile : Bool) (quasiDomicile : Bool) :
    territorialBindingGate addressee domicile quasiDomicile false = false := by
  cases addressee <;> cases domicile <;> cases quasiDomicile <;> decide

/-- Sufficient local test: fixing addressee = true, quasiDomicile = true, present = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem territorialBindingGate_sufficient (domicile : Bool) :
    territorialBindingGate true domicile true true = true := by
  cases domicile <;> decide

/-- §2: exemption even for an addressee; no inference about applicability in another territory. -/
def universalTerritoryExemption (actuallyPresent : Bool) (universalLawNotInForceHere : Bool) : Bool :=
  (actuallyPresent && universalLawNotInForceHere)

/-- Sufficient local test: fixing universalLawNotInForceHere = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem universalTerritoryExemption_blocked (actuallyPresent : Bool) :
    universalTerritoryExemption actuallyPresent false = false := by
  cases actuallyPresent <;> decide

end CanonLaw.BookI.Canon12
