import Std

namespace CanonLaw.BookVI.Canon1356

/- Canon 1356: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 item 1: author competence subject to consultation. -/
def preceptAuthorRemissionGate (preceptNotIssuedHolySee : Bool) (authorOfPrecept : Bool) : Bool :=
  (preceptNotIssuedHolySee && authorOfPrecept)

/-- Sufficient local test: fixing authorOfPrecept = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preceptAuthorRemissionGate_blocked (preceptNotIssuedHolySee : Bool) :
    preceptAuthorRemissionGate preceptNotIssuedHolySee false = false := by
  cases preceptNotIssuedHolySee <;> decide

/-- Origin ordinary route; consultation separate. -/
def preceptOriginOrdinaryRemissionRoute (preceptNotIssuedHolySee : Bool) (ordinaryInitiatedOrImposedDeclared : Bool) : Bool :=
  (preceptNotIssuedHolySee && ordinaryInitiatedOrImposedDeclared)

/-- Sufficient local test: fixing ordinaryInitiatedOrImposedDeclared = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preceptOriginOrdinaryRemissionRoute_blocked (preceptNotIssuedHolySee : Bool) :
    preceptOriginOrdinaryRemissionRoute preceptNotIssuedHolySee false = false := by
  cases preceptNotIssuedHolySee <;> decide

/-- Local ordinary route; consultation separate. -/
def preceptLocalOrdinaryRemissionRoute (preceptNotIssuedHolySee : Bool) (ordinaryOfActualLocation : Bool) : Bool :=
  (preceptNotIssuedHolySee && ordinaryOfActualLocation)

/-- Sufficient local test: fixing ordinaryOfActualLocation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preceptLocalOrdinaryRemissionRoute_blocked (preceptNotIssuedHolySee : Bool) :
    preceptLocalOrdinaryRemissionRoute preceptNotIssuedHolySee false = false := by
  cases preceptNotIssuedHolySee <;> decide

/-- Consult author or imposer/declarer before remission. -/
def preceptRemissionConsultationDuty (preceptPenaltyRemission : Bool) (extraordinaryImpossibility : Bool) : Bool :=
  (preceptPenaltyRemission && (!extraordinaryImpossibility))

/-- Sufficient local test: fixing extraordinaryImpossibility = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preceptRemissionConsultationDuty_blocked (preceptPenaltyRemission : Bool) :
    preceptRemissionConsultationDuty preceptPenaltyRemission true = false := by
  cases preceptPenaltyRemission <;> decide

end CanonLaw.BookVI.Canon1356
