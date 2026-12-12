import Std

namespace CanonLaw.BookVII.Canon1559

/- Canon 1559: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Party ordinarily excluded from witness examination unless admitted. -/
def partyPresenceGate (judgeAdmitsParty : Bool) : Bool :=
  judgeAdmitsParty

/-- Representatives normally attend unless judge decrees secrecy. -/
def representativeWitnessAttendance (advocateOrProcurator : Bool) (secretExaminationRequired : Bool) : Bool :=
  (advocateOrProcurator && (!secretExaminationRequired))

/-- Sufficient local test: fixing secretExaminationRequired = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem representativeWitnessAttendance_blocked (advocateOrProcurator : Bool) :
    representativeWitnessAttendance advocateOrProcurator true = false := by
  cases advocateOrProcurator <;> decide

/-- Subject to marriage-party exclusion 1677 §2. -/
def partyWitnessAttendanceWithSpecialLaw (judgeAdmitsParty : Bool) (noSpecialExclusion : Bool) : Bool :=
  (judgeAdmitsParty && noSpecialExclusion)

/-- Sufficient local test: fixing noSpecialExclusion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem partyWitnessAttendanceWithSpecialLaw_blocked (judgeAdmitsParty : Bool) :
    partyWitnessAttendanceWithSpecialLaw judgeAdmitsParty false = false := by
  cases judgeAdmitsParty <;> decide

end CanonLaw.BookVII.Canon1559
