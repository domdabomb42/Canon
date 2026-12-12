import Std

namespace CanonLaw.BookII.Canon548

/- Canon 548: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: excludes Mass for people obligation. -/
def defaultAssistanceDuty (parochialVicar : Bool) (contraryLetter : Bool) (massForPeople : Bool) : Bool :=
  (parochialVicar && (!contraryLetter) && (!massForPeople))

/-- Sufficient local test: fixing massForPeople = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem defaultAssistanceDuty_blocked (parochialVicar : Bool) (contraryLetter : Bool) :
    defaultAssistanceDuty parochialVicar contraryLetter true = false := by
  cases parochialVicar <;> cases contraryLetter <;> decide

/-- [p1] Mandate specifies duties within canons, statutes, bishop letter. -/
def vicarMandateScope (parochialVicar : Bool) (mandateConsistentWithHigherNorms : Bool) : Bool :=
  (parochialVicar && mandateConsistentWithHigherNorms)

/-- Sufficient local test: fixing mandateConsistentWithHigherNorms = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicarMandateScope_blocked (parochialVicar : Bool) :
    vicarMandateScope parochialVicar false = false := by
  cases parochialVicar <;> decide

/-- [p3] Regular reporting to pastor for joint care. -/
def vicarReportingDuty (parochialVicar : Bool) : Bool :=
  parochialVicar

end CanonLaw.BookII.Canon548
