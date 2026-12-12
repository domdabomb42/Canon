import Std

namespace CanonLaw.BookVI.Canon1335

/- Canon 1335: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: suspension of specified prohibitions. -/
def deathCensureException (censureProhibitsSacramentOrGovernance : Bool) (necessaryForFaithfulInDangerDeath : Bool) : Bool :=
  (censureProhibitsSacramentOrGovernance && necessaryForFaithfulInDangerDeath)

/-- Sufficient local test: fixing necessaryForFaithfulInDangerDeath = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deathCensureException_blocked (censureProhibitsSacramentOrGovernance : Bool) :
    deathCensureException censureProhibitsSacramentOrGovernance false = false := by
  cases censureProhibitsSacramentOrGovernance <;> decide

/-- Additional expiatory penalties discretionary within competence. -/
def additionalExpiatoryPenaltyGate (competentAuthority : Bool) (imposesOrDeclaresCensure : Bool) (necessaryForJusticeOrScandal : Bool) : Bool :=
  (competentAuthority && imposesOrDeclaresCensure && necessaryForJusticeOrScandal)

/-- Sufficient local test: fixing necessaryForJusticeOrScandal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalExpiatoryPenaltyGate_blocked (competentAuthority : Bool) (imposesOrDeclaresCensure : Bool) :
    additionalExpiatoryPenaltyGate competentAuthority imposesOrDeclaresCensure false = false := by
  cases competentAuthority <;> cases imposesOrDeclaresCensure <;> decide

/-- Suspension of prohibition for request; just reason for requesting separately. -/
def undeclaredCensureRequestException (undeclaredAutomaticCensure : Bool) (prohibitsRelevantAct : Bool) (faithfulRequestsAct : Bool) : Bool :=
  (undeclaredAutomaticCensure && prohibitsRelevantAct && faithfulRequestsAct)

/-- Sufficient local test: fixing faithfulRequestsAct = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem undeclaredCensureRequestException_blocked (undeclaredAutomaticCensure : Bool) (prohibitsRelevantAct : Bool) :
    undeclaredCensureRequestException undeclaredAutomaticCensure prohibitsRelevantAct false = false := by
  cases undeclaredAutomaticCensure <;> cases prohibitsRelevantAct <;> decide

/-- Permission to request, not unconditional right to minister's compliance. -/
def requestLawfulness (faithfulRequestsRelevantAct : Bool) (justReason : Bool) : Bool :=
  (faithfulRequestsRelevantAct && justReason)

/-- Sufficient local test: fixing justReason = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem requestLawfulness_blocked (faithfulRequestsRelevantAct : Bool) :
    requestLawfulness faithfulRequestsRelevantAct false = false := by
  cases faithfulRequestsRelevantAct <;> decide

end CanonLaw.BookVI.Canon1335
