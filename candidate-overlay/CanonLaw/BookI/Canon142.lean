import Std

namespace CanonLaw.BookI.Canon142

/- Canon 142: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: classified cessation grounds, acceptance includes notification. -/
def delegationCessation (fulfilled : Bool) (expired : Bool) (quotaReached : Bool) (purposeCeased : Bool) (revocationCommunicated : Bool) (resignationAccepted : Bool) (delegatorEnds : Bool) (cessationClause : Bool) : Bool :=
  (fulfilled || expired || quotaReached || purposeCeased || revocationCommunicated || resignationAccepted || (delegatorEnds && cessationClause))

/-- Sufficient local test: fixing resignationAccepted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem delegationCessation_sufficient (fulfilled : Bool) (expired : Bool) (quotaReached : Bool) (purposeCeased : Bool) (revocationCommunicated : Bool) (delegatorEnds : Bool) (cessationClause : Bool) :
    delegationCessation fulfilled expired quotaReached purposeCeased revocationCommunicated true delegatorEnds cessationClause = true := by
  cases fulfilled <;> cases expired <;> cases quotaReached <;> cases purposeCeased <;> cases revocationCommunicated <;> cases delegatorEnds <;> cases cessationClause <;> decide

/-- §2: limited validity exception for temporal lapse; other validity conditions separate. -/
def inadvertentInternalValidity (internalOnly : Bool) (inadvertent : Bool) (timeExpired : Bool) : Bool :=
  (internalOnly && inadvertent && timeExpired)

/-- Sufficient local test: fixing timeExpired = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem inadvertentInternalValidity_blocked (internalOnly : Bool) (inadvertent : Bool) :
    inadvertentInternalValidity internalOnly inadvertent false = false := by
  cases internalOnly <;> cases inadvertent <;> decide

end CanonLaw.BookI.Canon142
