import Std

namespace CanonLaw.BookII.Canon595

/- Canon 595: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: competence for whole-institute major affairs. -/
def majorMatterGate (principalSeatBishop : Bool) (exceedsInternalAuthority : Bool) (reservedToSee : Bool) (multipleDioceses : Bool) (otherBishopsConsulted : Bool) : Bool :=
  (principalSeatBishop && exceedsInternalAuthority && (!reservedToSee) && ((!multipleDioceses) || otherBishopsConsulted))

/-- Sufficient local test: fixing reservedToSee = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem majorMatterGate_blocked (principalSeatBishop : Bool) (exceedsInternalAuthority : Bool) (multipleDioceses : Bool) (otherBishopsConsulted : Bool) :
    majorMatterGate principalSeatBishop exceedsInternalAuthority true multipleDioceses otherBishopsConsulted = false := by
  cases principalSeatBishop <;> cases exceedsInternalAuthority <;> cases multipleDioceses <;> cases otherBishopsConsulted <;> decide

/-- [p2] Local dispensation competence, not constitutional amendment. -/
def diocesanConstitutionDispensationGate (diocesanBishop : Bool) (instituteDiocesanRight : Bool) (particularCase : Bool) : Bool :=
  (diocesanBishop && instituteDiocesanRight && particularCase)

/-- Sufficient local test: fixing particularCase = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanConstitutionDispensationGate_blocked (diocesanBishop : Bool) (instituteDiocesanRight : Bool) :
    diocesanConstitutionDispensationGate diocesanBishop instituteDiocesanRight false = false := by
  cases diocesanBishop <;> cases instituteDiocesanRight <;> decide

end CanonLaw.BookII.Canon595
