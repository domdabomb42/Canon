import Std

namespace CanonLaw.BookIV.Canon1036

/- Canon 1036: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Written declaration requirements. -/
def declarationGate (handwritten : Bool) (signed : Bool) (freeRequest : Bool) (lifelongMinistryAttested : Bool) : Bool :=
  (handwritten && signed && freeRequest && lifelongMinistryAttested)

/-- Sufficient local test: fixing lifelongMinistryAttested = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem declarationGate_blocked (handwritten : Bool) (signed : Bool) (freeRequest : Bool) :
    declarationGate handwritten signed freeRequest false = false := by
  cases handwritten <;> cases signed <;> cases freeRequest <;> decide

/-- Declaration to proper bishop or competent major superior. -/
def declarationRecipientGate (properBishop : Bool) (competentMajorSuperior : Bool) : Bool :=
  (properBishop || competentMajorSuperior)

/-- Sufficient local test: fixing competentMajorSuperior = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem declarationRecipientGate_sufficient (properBishop : Bool) :
    declarationRecipientGate properBishop true = true := by
  cases properBishop <;> decide

end CanonLaw.BookIV.Canon1036
