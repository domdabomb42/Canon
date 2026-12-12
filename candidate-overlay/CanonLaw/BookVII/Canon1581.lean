import Std

namespace CanonLaw.BookVII.Canon1581

/- Canon 1581: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: private expert designation. -/
def privateExpertGate (partyDesignates : Bool) (judgeApproves : Bool) : Bool :=
  (partyDesignates && judgeApproves)

/-- Sufficient local test: fixing judgeApproves = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateExpertGate_blocked (partyDesignates : Bool) :
    privateExpertGate partyDesignates false = false := by
  cases partyDesignates <;> decide

/-- p2: Conditional inspection. -/
def privateExpertInspectionGate (privateExpert : Bool) (judgeAllows : Bool) (inspectionNecessary : Bool) : Bool :=
  (privateExpert && judgeAllows && inspectionNecessary)

/-- Sufficient local test: fixing inspectionNecessary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateExpertInspectionGate_blocked (privateExpert : Bool) (judgeAllows : Bool) :
    privateExpertInspectionGate privateExpert judgeAllows false = false := by
  cases privateExpert <;> cases judgeAllows <;> decide

/-- p2: Own report always permitted. -/
def privateExpertOwnReportRight (privateExpert : Bool) : Bool :=
  privateExpert

end CanonLaw.BookVII.Canon1581
