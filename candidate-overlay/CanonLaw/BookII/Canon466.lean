import Std

namespace CanonLaw.BookII.Canon466

/- Canon 466: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Sole legislator; other votes consultative. -/
def legislativeCompetence (diocesanBishop : Bool) (diocesanSynod : Bool) : Bool :=
  (diocesanBishop && diocesanSynod)

/-- Sufficient local test: fixing diocesanSynod = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legislativeCompetence_blocked (diocesanBishop : Bool) :
    legislativeCompetence diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [main] Only bishop signs and authorizes publication. -/
def synodDeclarationPublicationGate (bishopSigned : Bool) (bishopAuthority : Bool) : Bool :=
  (bishopSigned && bishopAuthority)

/-- Sufficient local test: fixing bishopAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem synodDeclarationPublicationGate_blocked (bishopSigned : Bool) :
    synodDeclarationPublicationGate bishopSigned false = false := by
  cases bishopSigned <;> decide

end CanonLaw.BookII.Canon466
