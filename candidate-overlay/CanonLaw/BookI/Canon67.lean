import Std

namespace CanonLaw.BookI.Canon67

/- Canon 67: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: specifically expressed particular matter. -/
def particularPrevails (contrary : Bool) (sameMatter : Bool) (specificExpression : Bool) (particularAgainstGeneral : Bool) : Bool :=
  (contrary && sameMatter && specificExpression && particularAgainstGeneral)

/-- Sufficient local test: fixing particularAgainstGeneral = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularPrevails_blocked (contrary : Bool) (sameMatter : Bool) (specificExpression : Bool) :
    particularPrevails contrary sameMatter specificExpression false = false := by
  cases contrary <;> cases sameMatter <;> cases specificExpression <;> decide

/-- §2: earlier rescript priority, unlike decree c.53; exception defeats this priority, not automatic later validity. -/
def earlierPrevails (contrary : Bool) (sameMatter : Bool) (equalSpecificity : Bool) (strictlyEarlier : Bool) (laterMentionsEarlier : Bool) (maliciousOrNegligentNonuse : Bool) : Bool :=
  (contrary && sameMatter && equalSpecificity && strictlyEarlier && (!(laterMentionsEarlier || maliciousOrNegligentNonuse)))

/-- Sufficient local test: fixing maliciousOrNegligentNonuse = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem earlierPrevails_blocked (contrary : Bool) (sameMatter : Bool) (equalSpecificity : Bool) (strictlyEarlier : Bool) (laterMentionsEarlier : Bool) :
    earlierPrevails contrary sameMatter equalSpecificity strictlyEarlier laterMentionsEarlier true = false := by
  cases contrary <;> cases sameMatter <;> cases equalSpecificity <;> cases strictlyEarlier <;> cases laterMentionsEarlier <;> decide

/-- §3: recourse to issuer when validity doubtful. -/
def mustConsultIssuer (invalidityDoubt : Bool) : Bool :=
  invalidityDoubt

/-- §2: defeats earlier priority on this rule, not automatic later validity. -/
def earlierPriorityException (expressMention : Bool) (maliciousOrGrosslyNegligentNonuse : Bool) : Bool :=
  (expressMention || maliciousOrGrosslyNegligentNonuse)

/-- Sufficient local test: fixing maliciousOrGrosslyNegligentNonuse = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem earlierPriorityException_sufficient (expressMention : Bool) :
    earlierPriorityException expressMention true = true := by
  cases expressMention <;> decide

end CanonLaw.BookI.Canon67
