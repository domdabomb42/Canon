import Std

namespace CanonLaw.BookIV.Canon1023

/- Canon 1023: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Authority cessation alone does not lapse letters. -/
def lettersSurviveIssuerLoss (granted : Bool) (notLimitedOrRevoked : Bool) (issuerLostAuthority : Bool) : Bool :=
  (granted && notLimitedOrRevoked && issuerLostAuthority)

/-- Sufficient local test: fixing issuerLostAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lettersSurviveIssuerLoss_blocked (granted : Bool) (notLimitedOrRevoked : Bool) :
    lettersSurviveIssuerLoss granted notLimitedOrRevoked false = false := by
  cases granted <;> cases notLimitedOrRevoked <;> decide

/-- Grantor or successor may limit/revoke dimissorial letters. -/
def letterLimitationRevocationCompetence (grantor : Bool) (successor : Bool) : Bool :=
  (grantor || successor)

/-- Sufficient local test: fixing successor = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem letterLimitationRevocationCompetence_sufficient (grantor : Bool) :
    letterLimitationRevocationCompetence grantor true = true := by
  cases grantor <;> decide

end CanonLaw.BookIV.Canon1023
