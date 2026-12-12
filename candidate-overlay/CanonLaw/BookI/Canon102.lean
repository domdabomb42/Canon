import Std

namespace CanonLaw.BookI.Canon102

/- Canon 102: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: qualifying residence plus intent or five completed years. -/
def domicileAcquired (residence : Bool) (inParishOrDiocese : Bool) (intentPermanent : Bool) (completeYears : Nat) : Bool :=
  (residence && inParishOrDiocese && (intentPermanent || (decide (completeYears ≥ 5))))

/-- §2: qualifying residence plus intent or three completed months. -/
def quasiAcquired (residence : Bool) (inParishOrDiocese : Bool) (intentThreeMonths : Bool) (completeMonths : Nat) : Bool :=
  (residence && inParishOrDiocese && (intentThreeMonths || (decide (completeMonths ≥ 3))))

/-- §3: domicile or quasi within parish territory. -/
def parochial (homeAcquired : Bool) (withinParish : Bool) : Bool :=
  (homeAcquired && withinParish)

/-- Sufficient local test: fixing withinParish = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parochial_blocked (homeAcquired : Bool) :
    parochial homeAcquired false = false := by
  cases homeAcquired <;> decide

/-- §3: includes parochial; not exclusive category. -/
def diocesan (homeAcquired : Bool) (withinDiocese : Bool) : Bool :=
  (homeAcquired && withinDiocese)

/-- Sufficient local test: fixing withinDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesan_blocked (homeAcquired : Bool) :
    diocesan homeAcquired false = false := by
  cases homeAcquired <;> decide

end CanonLaw.BookI.Canon102
