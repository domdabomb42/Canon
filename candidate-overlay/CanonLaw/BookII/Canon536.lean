import Std

namespace CanonLaw.BookII.Canon536

/- Canon 536: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: conditional establishment duty. -/
def parishPastoralCouncilGate (bishopJudgesOpportune : Bool) (presbyteralCouncilHeard : Bool) : Bool :=
  (bishopJudgesOpportune && presbyteralCouncilHeard)

/-- Sufficient local test: fixing presbyteralCouncilHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parishPastoralCouncilGate_blocked (bishopJudgesOpportune : Bool) :
    parishPastoralCouncilGate bishopJudgesOpportune false = false := by
  cases bishopJudgesOpportune <;> decide

/-- [p2] No deliberative power by this provision. -/
def parishCouncilConsultativeOnly (parishPastoralCouncil : Bool) : Bool :=
  parishPastoralCouncil

end CanonLaw.BookII.Canon536
