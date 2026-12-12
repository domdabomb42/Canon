import Std

namespace CanonLaw.BookII.Canon339

/- Canon 339: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: deliberative participation category, other participants separately classified. -/
def deliberativeVote (bishop : Bool) (collegeMember : Bool) : Bool :=
  (bishop && collegeMember)

/-- Sufficient local test: fixing collegeMember = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deliberativeVote_blocked (bishop : Bool) :
    deliberativeVote bishop false = false := by
  cases bishop <;> decide

/-- [p2] Participation only in role determined by supreme authority; not necessarily deliberative vote. -/
def nonBishopCouncilParticipationGate (nonBishop : Bool) (supremeAuthorityCalled : Bool) (roleDefined : Bool) : Bool :=
  (nonBishop && supremeAuthorityCalled && roleDefined)

/-- Sufficient local test: fixing roleDefined = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonBishopCouncilParticipationGate_blocked (nonBishop : Bool) (supremeAuthorityCalled : Bool) :
    nonBishopCouncilParticipationGate nonBishop supremeAuthorityCalled false = false := by
  cases nonBishop <;> cases supremeAuthorityCalled <;> decide

end CanonLaw.BookII.Canon339
