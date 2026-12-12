import Std

namespace CanonLaw.BookII.Canon216

/- Canon 216: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- No undertaking may claim Catholic name without competent consent. -/
def catholicNameBar (claimsCatholicName : Bool) (competentConsent : Bool) : Bool :=
  (claimsCatholicName && (!competentConsent))

/-- Sufficient local test: fixing competentConsent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicNameBar_blocked (claimsCatholicName : Bool) :
    catholicNameBar claimsCatholicName true = false := by
  cases claimsCatholicName <;> decide

/-- Right to undertake or support apostolic action; naming permission separate. -/
def apostolicInitiativeRight (faithful : Bool) (accordingToStateAndCondition : Bool) (apostolicInitiative : Bool) : Bool :=
  (faithful && accordingToStateAndCondition && apostolicInitiative)

/-- Sufficient local test: fixing apostolicInitiative = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem apostolicInitiativeRight_blocked (faithful : Bool) (accordingToStateAndCondition : Bool) :
    apostolicInitiativeRight faithful accordingToStateAndCondition false = false := by
  cases faithful <;> cases accordingToStateAndCondition <;> decide

end CanonLaw.BookII.Canon216
