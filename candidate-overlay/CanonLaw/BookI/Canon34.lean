import Std

namespace CanonLaw.BookI.Canon34

/- Canon 34: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann29-34_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: instruction issuer competence. -/
def instructionIssuerGate (executive : Bool) (competent : Bool) : Bool :=
  (executive && competent)

/-- Sufficient local test: fixing competent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instructionIssuerGate_blocked (executive : Bool) :
    instructionIssuerGate executive false = false := by
  cases executive <;> decide

/-- §1: instruction binds in execution of law. -/
def instructionBinds (taskedWithExecution : Bool) (executingLaw : Bool) : Bool :=
  (taskedWithExecution && executingLaw)

/-- Sufficient local test: fixing executingLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instructionBinds_blocked (taskedWithExecution : Bool) :
    instructionBinds taskedWithExecution false = false := by
  cases taskedWithExecution <;> decide

/-- §2: no derogation and irreconcilable instruction lacks force. -/
def irreconcilableNoForce (irreconcilable : Bool) : Bool :=
  irreconcilable

/-- §3: competent express/implied revocation or cessation of law. -/
def cessationGround (issuerOrSuperiorCompetentRevocation : Bool) (underlyingLawCeases : Bool) : Bool :=
  (issuerOrSuperiorCompetentRevocation || underlyingLawCeases)

/-- Sufficient local test: fixing underlyingLawCeases = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cessationGround_sufficient (issuerOrSuperiorCompetentRevocation : Bool) :
    cessationGround issuerOrSuperiorCompetentRevocation true = true := by
  cases issuerOrSuperiorCompetentRevocation <;> decide

/-- §2: instruction does not derogate even where its wording is reconcilable. -/
def instructionNonDerogation (instruction : Bool) : Bool :=
  instruction

end CanonLaw.BookI.Canon34
