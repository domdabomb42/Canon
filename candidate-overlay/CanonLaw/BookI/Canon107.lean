import Std

namespace CanonLaw.BookI.Canon107

/- Canon 107: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: each home confers proper pastor and ordinary; multiple homes possible. -/
def homePastorOrdinary (domicile : Bool) (quasiDomicile : Bool) : Bool :=
  (domicile || quasiDomicile)

/-- Sufficient local test: fixing quasiDomicile = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem homePastorOrdinary_sufficient (domicile : Bool) :
    homePastorOrdinary domicile true = true := by
  cases domicile <;> decide

/-- §2: local pastor and ordinary of actual residence. -/
def transientLocalPastorOrdinary (transient : Bool) (actualResidenceHere : Bool) : Bool :=
  (transient && actualResidenceHere)

/-- Sufficient local test: fixing actualResidenceHere = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transientLocalPastorOrdinary_blocked (transient : Bool) :
    transientLocalPastorOrdinary transient false = false := by
  cases transient <;> decide

/-- §3: actual-residence pastor where only diocesan home. -/
def diocesanOnlyPastor (onlyDiocesanHome : Bool) (actualResidenceHere : Bool) : Bool :=
  (onlyDiocesanHome && actualResidenceHere)

/-- Sufficient local test: fixing actualResidenceHere = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanOnlyPastor_blocked (onlyDiocesanHome : Bool) :
    diocesanOnlyPastor onlyDiocesanHome false = false := by
  cases onlyDiocesanHome <;> decide

end CanonLaw.BookI.Canon107
