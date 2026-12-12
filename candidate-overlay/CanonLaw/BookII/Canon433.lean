import Std

namespace CanonLaw.BookII.Canon433

/- Canon 433: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: permission to unite neighboring provinces. -/
def regionFormationGate (holySee : Bool) (conferenceRequest : Bool) (advantageous : Bool) : Bool :=
  (holySee && conferenceRequest && advantageous)

/-- Sufficient local test: fixing advantageous = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem regionFormationGate_blocked (holySee : Bool) (conferenceRequest : Bool) :
    regionFormationGate holySee conferenceRequest false = false := by
  cases holySee <;> cases conferenceRequest <;> decide

/-- [p2] Not automatic personality from regional union. -/
def regionPersonalityPossible (region : Bool) (competentErectionAsJuridicPerson : Bool) : Bool :=
  (region && competentErectionAsJuridicPerson)

/-- Sufficient local test: fixing competentErectionAsJuridicPerson = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem regionPersonalityPossible_blocked (region : Bool) :
    regionPersonalityPossible region false = false := by
  cases region <;> decide

end CanonLaw.BookII.Canon433
