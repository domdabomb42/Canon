import Std

namespace CanonLaw.BookVII.Canon1629

/- Canon 1629: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 1: no appeal. -/
def papalSignaturaAppealBar (supremePontiffSentence : Bool) (signaturaSentence : Bool) : Bool :=
  (supremePontiffSentence || signaturaSentence)

/-- Sufficient local test: fixing signaturaSentence = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem papalSignaturaAppealBar_sufficient (supremePontiffSentence : Bool) :
    papalSignaturaAppealBar supremePontiffSentence true = true := by
  cases supremePontiffSentence <;> decide

/-- maini2: Exception allows combined appeal. -/
def nullSentenceAppealBar (nullSentence : Bool) (joinedNullityComplaint : Bool) : Bool :=
  (nullSentence && (!joinedNullityComplaint))

/-- Sufficient local test: fixing joinedNullityComplaint = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nullSentenceAppealBar_blocked (nullSentence : Bool) :
    nullSentenceAppealBar nullSentence true = false := by
  cases nullSentence <;> decide

/-- maini3: Ordinary appeal barred. -/
def resJudicataAppealBar (resJudicata : Bool) : Bool :=
  resJudicata

/-- maini4: Exception for joined appeal. -/
def nonDefinitiveDecreeAppealBar (decreeOrInterlocutory : Bool) (noDefinitiveForce : Bool) (joinedDefinitiveAppeal : Bool) : Bool :=
  (decreeOrInterlocutory && noDefinitiveForce && (!joinedDefinitiveAppeal))

/-- Sufficient local test: fixing joinedDefinitiveAppeal = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonDefinitiveDecreeAppealBar_blocked (decreeOrInterlocutory : Bool) (noDefinitiveForce : Bool) :
    nonDefinitiveDecreeAppealBar decreeOrInterlocutory noDefinitiveForce true = false := by
  cases decreeOrInterlocutory <;> cases noDefinitiveForce <;> decide

/-- maini5: Statutory no appeal category. -/
def expeditissimeAppealBar (lawRequiresPromptestDecision : Bool) : Bool :=
  lawRequiresPromptestDecision

end CanonLaw.BookVII.Canon1629
