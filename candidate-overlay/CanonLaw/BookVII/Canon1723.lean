import Std

namespace CanonLaw.BookVII.Canon1723

/- Canon 1723: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1717-1731_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: court must supply counsel before joinder. -/
def appointedDefenseDuty (accusedHasNoAdvocate : Bool) (beforeJoinder : Bool) : Bool :=
  (accusedHasNoAdvocate && beforeJoinder)

/-- Sufficient local test: fixing beforeJoinder = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem appointedDefenseDuty_blocked (accusedHasNoAdvocate : Bool) :
    appointedDefenseDuty accusedHasNoAdvocate false = false := by
  cases accusedHasNoAdvocate <;> decide

/-- p1: Invite appointment within judge-set period. -/
def inviteAccusedAdvocateDuty (judgeCitesAccused : Bool) : Bool :=
  judgeCitesAccused

/-- Remains until accused appoints own. -/
def appointedDefenseContinues (courtAppointedAdvocate : Bool) (accusedAppointsOwn : Bool) : Bool :=
  (courtAppointedAdvocate && (!accusedAppointsOwn))

/-- Sufficient local test: fixing accusedAppointsOwn = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem appointedDefenseContinues_blocked (courtAppointedAdvocate : Bool) :
    appointedDefenseContinues courtAppointedAdvocate true = false := by
  cases courtAppointedAdvocate <;> decide

end CanonLaw.BookVII.Canon1723
