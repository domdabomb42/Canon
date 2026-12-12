import Std

namespace CanonLaw.BookI.Canon194

/- Canon 194: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: removal by law; enforceability separate. -/
def automaticRemoval (lostClericalState : Bool) (publicDefection : Bool) (clericAttemptedMarriage : Bool) : Bool :=
  (lostClericalState || publicDefection || clericAttemptedMarriage)

/-- Sufficient local test: fixing clericAttemptedMarriage = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem automaticRemoval_sufficient (lostClericalState : Bool) (publicDefection : Bool) :
    automaticRemoval lostClericalState publicDefection true = true := by
  cases lostClericalState <;> cases publicDefection <;> decide

/-- §2: declaration prerequisite for specified grounds. -/
def enforcementGate (groundDefectionOrMarriage : Bool) (competentDeclaration : Bool) : Bool :=
  ((!groundDefectionOrMarriage) || competentDeclaration)

/-- Sufficient local test: fixing competentDeclaration = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem enforcementGate_sufficient (groundDefectionOrMarriage : Bool) :
    enforcementGate groundDefectionOrMarriage true = true := by
  cases groundDefectionOrMarriage <;> decide

/-- §1 n.1: removal by law. -/
def clericalStateLossGround (lostClericalState : Bool) : Bool :=
  lostClericalState

/-- §1 n.2: removal by law, enforcement declaration separate. -/
def publicDefectionGround (publicDefectionFaithOrCommunion : Bool) : Bool :=
  publicDefectionFaithOrCommunion

/-- §1 n.3: even civil attempted marriage; enforcement declaration separate. -/
def attemptedMarriageGround (cleric : Bool) (attemptedMarriage : Bool) : Bool :=
  (cleric && attemptedMarriage)

/-- Sufficient local test: fixing attemptedMarriage = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem attemptedMarriageGround_blocked (cleric : Bool) :
    attemptedMarriageGround cleric false = false := by
  cases cleric <;> decide

end CanonLaw.BookI.Canon194
