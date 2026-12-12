import Std

namespace CanonLaw.BookII.Canon271

/- Canon 271: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: may not deny permission in specified circumstances; written arrangement duty separate. -/
def relocationPermissionDuty (prepared : Bool) (suitable : Bool) (requests : Bool) (graveClergyShortage : Bool) (ownTrueNecessity : Bool) : Bool :=
  (prepared && suitable && requests && graveClergyShortage && (!ownTrueNecessity))

/-- Sufficient local test: fixing ownTrueNecessity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem relocationPermissionDuty_blocked (prepared : Bool) (suitable : Bool) (requests : Bool) (graveClergyShortage : Bool) :
    relocationPermissionDuty prepared suitable requests graveClergyShortage true = false := by
  cases prepared <;> cases suitable <;> cases requests <;> cases graveClergyShortage <;> decide

/-- [p1] Determine rights and duties with receiving bishop in writing. -/
def relocationWrittenAgreementDuty (bishop : Bool) (qualifyingRelocation : Bool) : Bool :=
  (bishop && qualifyingRelocation)

/-- Sufficient local test: fixing qualifyingRelocation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem relocationWrittenAgreementDuty_blocked (bishop : Bool) :
    relocationWrittenAgreementDuty bishop false = false := by
  cases bishop <;> decide

/-- [p2] Renewable limited relocation distinct from transfer of incardination. -/
def temporaryRelocationGate (bishop : Bool) (ownCleric : Bool) (fixedTerm : Bool) (retainsOriginalIncardination : Bool) : Bool :=
  (bishop && ownCleric && fixedTerm && retainsOriginalIncardination)

/-- Sufficient local test: fixing retainsOriginalIncardination = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporaryRelocationGate_blocked (bishop : Bool) (ownCleric : Bool) (fixedTerm : Bool) :
    temporaryRelocationGate bishop ownCleric fixedTerm false = false := by
  cases bishop <;> cases ownCleric <;> cases fixedTerm <;> decide

/-- [p2] Rights as if ministry remained in originating church. -/
def returnRightsPreserved (temporaryRelocation : Bool) (returnsToOrigin : Bool) : Bool :=
  (temporaryRelocation && returnsToOrigin)

/-- Sufficient local test: fixing returnsToOrigin = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem returnRightsPreserved_blocked (temporaryRelocation : Bool) :
    returnRightsPreserved temporaryRelocation false = false := by
  cases temporaryRelocation <;> decide

/-- [p3] Both recall and denial routes share procedural safeguards. -/
def recallOrResidenceDenialGate (competentSendingOrReceivingBishop : Bool) (justCause : Bool) (agreementObserved : Bool) (naturalEquityObserved : Bool) : Bool :=
  (competentSendingOrReceivingBishop && justCause && agreementObserved && naturalEquityObserved)

/-- Sufficient local test: fixing naturalEquityObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem recallOrResidenceDenialGate_blocked (competentSendingOrReceivingBishop : Bool) (justCause : Bool) (agreementObserved : Bool) :
    recallOrResidenceDenialGate competentSendingOrReceivingBishop justCause agreementObserved false = false := by
  cases competentSendingOrReceivingBishop <;> cases justCause <;> cases agreementObserved <;> decide

end CanonLaw.BookII.Canon271
