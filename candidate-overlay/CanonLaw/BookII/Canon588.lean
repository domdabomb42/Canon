import Std

namespace CanonLaw.BookII.Canon588

/- Canon 588: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: classification of lay institute; §2 rescript-sensitive. -/
def layInstituteGate (ecclesiasticalRecognition : Bool) (properFunctionNoSacredOrders : Bool) : Bool :=
  (ecclesiasticalRecognition && properFunctionNoSacredOrders)

/-- Sufficient local test: fixing properFunctionNoSacredOrders = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layInstituteGate_blocked (ecclesiasticalRecognition : Bool) :
    layInstituteGate ecclesiasticalRecognition false = false := by
  cases ecclesiasticalRecognition <;> decide

/-- [p1] Consecration itself neither clerical nor lay classification. -/
def consecratedStateNotRank (consecratedState : Bool) (claimClericalStatusSolelyFromState : Bool) : Bool :=
  (consecratedState && claimClericalStatusSolelyFromState)

/-- Sufficient local test: fixing claimClericalStatusSolelyFromState = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consecratedStateNotRank_blocked (consecratedState : Bool) :
    consecratedStateNotRank consecratedState false = false := by
  cases consecratedState <;> decide

/-- [p2] Default definition; special permission for lay superiors under 2022 rescript separate. -/
def clericalInstituteClassificationGate (clericsGovern : Bool) (exerciseSacredOrders : Bool) (recognizedByChurchAuthority : Bool) : Bool :=
  (clericsGovern && exerciseSacredOrders && recognizedByChurchAuthority)

/-- Sufficient local test: fixing recognizedByChurchAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericalInstituteClassificationGate_blocked (clericsGovern : Bool) (exerciseSacredOrders : Bool) :
    clericalInstituteClassificationGate clericsGovern exerciseSacredOrders false = false := by
  cases clericsGovern <;> cases exerciseSacredOrders <;> decide

end CanonLaw.BookII.Canon588
