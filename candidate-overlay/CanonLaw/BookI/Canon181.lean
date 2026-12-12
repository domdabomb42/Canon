import Std

namespace CanonLaw.BookI.Canon181

/- Canon 181: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: exact two-thirds threshold for positive total and physically possible count; other validity conditions separate. -/
def twoThirdsGate (votes : Nat) (total : Nat) : Bool :=
  ((decide (total > 0)) && (decide (votes ≤ total)) && (decide ((3 * votes) ≥ (2 * total))))

/-- §2: dual formula counts as postulation when impediment exists. -/
def postulationFormulaGate (postulateOrEquivalent : Bool) (dualElectOrPostulate : Bool) (impediment : Bool) : Bool :=
  (postulateOrEquivalent || (dualElectOrPostulate && impediment))

/-- Sufficient local test: fixing postulateOrEquivalent = false, impediment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem postulationFormulaGate_blocked (dualElectOrPostulate : Bool) :
    postulationFormulaGate false dualElectOrPostulate false = false := by
  cases dualElectOrPostulate <;> decide

/-- Sufficient local test: fixing postulateOrEquivalent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem postulationFormulaGate_sufficient (dualElectOrPostulate : Bool) (impediment : Bool) :
    postulationFormulaGate true dualElectOrPostulate impediment = true := by
  cases dualElectOrPostulate <;> cases impediment <;> decide

/-- §2: dual formula election when no impediment, other vote requirements separate. -/
def dualFormulaElection (dualElectOrPostulate : Bool) (impediment : Bool) : Bool :=
  (dualElectOrPostulate && (!impediment))

/-- Sufficient local test: fixing impediment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dualFormulaElection_blocked (dualElectOrPostulate : Bool) :
    dualFormulaElection dualElectOrPostulate true = false := by
  cases dualElectOrPostulate <;> decide

end CanonLaw.BookI.Canon181
