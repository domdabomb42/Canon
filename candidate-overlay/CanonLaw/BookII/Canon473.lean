import Std

namespace CanonLaw.BookII.Canon473

/- Canon 473: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: priestly requirement. -/
def moderatorQualificationGate (curialModeratorCandidate : Bool) (priest : Bool) : Bool :=
  (curialModeratorCandidate && priest)

/-- Sufficient local test: fixing priest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem moderatorQualificationGate_blocked (curialModeratorCandidate : Bool) :
    moderatorQualificationGate curialModeratorCandidate false = false := by
  cases curialModeratorCandidate <;> decide

/-- [p1] Coordinate administrative affairs for diocesan good. -/
def diocesanAdministrationCoordinationDuty (diocesanBishop : Bool) : Bool :=
  diocesanBishop

/-- [p2] Coordination by bishop personally. -/
def vicarsPastoralCoordinationDuty (diocesanBishop : Bool) : Bool :=
  diocesanBishop

/-- [p4] Council of vicars general and episcopal vicars. -/
def episcopalCouncilErectionGate (bishop : Bool) (judgesExpedient : Bool) : Bool :=
  (bishop && judgesExpedient)

/-- Sufficient local test: fixing judgesExpedient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem episcopalCouncilErectionGate_blocked (bishop : Bool) :
    episcopalCouncilErectionGate bishop false = false := by
  cases bishop <;> decide

end CanonLaw.BookII.Canon473
