import Std

namespace CanonLaw.BookVII.Canon1400

/- Canon 1400: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: administrative disputes only specified forum. -/
def administrativeControversyForumGate (administrativePowerAct : Bool) (superiorOrAdministrativeTribunal : Bool) : Bool :=
  ((!administrativePowerAct) || superiorOrAdministrativeTribunal)

/-- Sufficient local test: fixing superiorOrAdministrativeTribunal = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administrativeControversyForumGate_sufficient (administrativePowerAct : Bool) :
    administrativeControversyForumGate administrativePowerAct true = true := by
  cases administrativePowerAct <;> decide

/-- §1 n.1: alternative trial objects. -/
def rightsOrJuridicFactsTrialObject (pursuitOrVindicationOfRight : Bool) (declarationOfJuridicFact : Bool) : Bool :=
  (pursuitOrVindicationOfRight || declarationOfJuridicFact)

/-- Sufficient local test: fixing declarationOfJuridicFact = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rightsOrJuridicFactsTrialObject_sufficient (pursuitOrVindicationOfRight : Bool) :
    rightsOrJuridicFactsTrialObject pursuitOrVindicationOfRight true = true := by
  cases pursuitOrVindicationOfRight <;> decide

/-- §1 n.2: penal trial object. -/
def penalTrialObject (impositionOrDeclarationOfPenalty : Bool) (canonicalDelict : Bool) : Bool :=
  (impositionOrDeclarationOfPenalty && canonicalDelict)

/-- Sufficient local test: fixing canonicalDelict = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penalTrialObject_blocked (impositionOrDeclarationOfPenalty : Bool) :
    penalTrialObject impositionOrDeclarationOfPenalty false = false := by
  cases impositionOrDeclarationOfPenalty <;> decide

end CanonLaw.BookVII.Canon1400
