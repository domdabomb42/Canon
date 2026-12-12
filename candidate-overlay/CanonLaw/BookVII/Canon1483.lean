import Std

namespace CanonLaw.BookVII.Canon1483

/- Canon 1483: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Advocate qualification conditions. -/
def advocateQualificationGate (major : Bool) (goodReputation : Bool) (catholicOrBishopException : Bool) (expertInCanonLaw : Bool) (bishopApproved : Bool) : Bool :=
  (major && goodReputation && catholicOrBishopException && expertInCanonLaw && bishopApproved)

/-- Sufficient local test: fixing bishopApproved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem advocateQualificationGate_blocked (major : Bool) (goodReputation : Bool) (catholicOrBishopException : Bool) (expertInCanonLaw : Bool) :
    advocateQualificationGate major goodReputation catholicOrBishopException expertInCanonLaw false = false := by
  cases major <;> cases goodReputation <;> cases catholicOrBishopException <;> cases expertInCanonLaw <;> decide

/-- Separate procurator from advocate requirements. -/
def procuratorBasicQualification (major : Bool) (goodReputation : Bool) : Bool :=
  (major && goodReputation)

/-- Sufficient local test: fixing goodReputation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem procuratorBasicQualification_blocked (major : Bool) :
    procuratorBasicQualification major false = false := by
  cases major <;> decide

/-- Doctorate or actual expertise alternatives. -/
def advocateDegreeOrExpertiseGate (major : Bool) (goodReputation : Bool) (catholicOrBishopException : Bool) (doctorate : Bool) (trulyExpert : Bool) (bishopApproved : Bool) : Bool :=
  (major && goodReputation && catholicOrBishopException && (doctorate || trulyExpert) && bishopApproved)

/-- Sufficient local test: fixing bishopApproved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem advocateDegreeOrExpertiseGate_blocked (major : Bool) (goodReputation : Bool) (catholicOrBishopException : Bool) (doctorate : Bool) (trulyExpert : Bool) :
    advocateDegreeOrExpertiseGate major goodReputation catholicOrBishopException doctorate trulyExpert false = false := by
  cases major <;> cases goodReputation <;> cases catholicOrBishopException <;> cases doctorate <;> cases trulyExpert <;> decide

end CanonLaw.BookVII.Canon1483
