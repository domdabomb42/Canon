import Std

namespace CanonLaw.BookII.Canon448

/- Canon 448: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: alternative territorial extent. -/
def nonNationalConferenceGate (apostolicSee : Bool) (diocesanBishopsHeard : Bool) (suitableCircumstances : Bool) : Bool :=
  (apostolicSee && diocesanBishopsHeard && suitableCircumstances)

/-- Sufficient local test: fixing suitableCircumstances = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonNationalConferenceGate_blocked (apostolicSee : Bool) (diocesanBishopsHeard : Bool) :
    nonNationalConferenceGate apostolicSee diocesanBishopsHeard false = false := by
  cases apostolicSee <;> cases diocesanBishopsHeard <;> decide

/-- [p1] Default territorial configuration. -/
def nationalConferenceDefault (conference : Bool) (noSpecialTerritorialArrangement : Bool) : Bool :=
  (conference && noSpecialTerritorialArrangement)

/-- Sufficient local test: fixing noSpecialTerritorialArrangement = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nationalConferenceDefault_blocked (conference : Bool) :
    nationalConferenceDefault conference false = false := by
  cases conference <;> decide

end CanonLaw.BookII.Canon448
