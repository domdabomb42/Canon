import Std

namespace CanonLaw.BookVI.Canon1395

/- Canon 1395: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: statutory sanction ground, safeguarding and civil obligations independent. -/
def coerciveSexualOffenceGround (cleric : Bool) (adjudicatedCoerciveSexualOffenceUnderParagraph3 : Bool) : Bool :=
  (cleric && adjudicatedCoerciveSexualOffenceUnderParagraph3)

/-- Sufficient local test: fixing adjudicatedCoerciveSexualOffenceUnderParagraph3 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem coerciveSexualOffenceGround_blocked (cleric : Bool) :
    coerciveSexualOffenceGround cleric false = false := by
  cases cleric <;> decide

/-- Suspension ground, escalation after warning. -/
def concubinageOrPersistentScandalGround (cleric : Bool) (concubinageNot1394 : Bool) (persistentExternalSexualSinCausingScandal : Bool) : Bool :=
  (cleric && (concubinageNot1394 || persistentExternalSexualSinCausingScandal))

/-- Sufficient local test: fixing cleric = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem concubinageOrPersistentScandalGround_blocked (concubinageNot1394 : Bool) (persistentExternalSexualSinCausingScandal : Bool) :
    concubinageOrPersistentScandalGround false concubinageNot1394 persistentExternalSexualSinCausingScandal = false := by
  cases concubinageNot1394 <;> cases persistentExternalSexualSinCausingScandal <;> decide

/-- Sufficient local test: fixing cleric = true, persistentExternalSexualSinCausingScandal = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem concubinageOrPersistentScandalGround_sufficient (concubinageNot1394 : Bool) :
    concubinageOrPersistentScandalGround true concubinageNot1394 true = true := by
  cases concubinageNot1394 <;> decide

/-- Progressive penalties possible up to dismissal. -/
def continuedOffenceEscalationGate (offence1395p1 : Bool) (warned : Bool) (persists : Bool) : Bool :=
  (offence1395p1 && warned && persists)

/-- Sufficient local test: fixing persists = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem continuedOffenceEscalationGate_blocked (offence1395p1 : Bool) (warned : Bool) :
    continuedOffenceEscalationGate offence1395p1 warned false = false := by
  cases offence1395p1 <;> cases warned <;> decide

/-- Just penalties, dismissal where warranted. -/
def otherPublicSexualOffenceGround (cleric : Bool) (otherSixthCommandmentOffence : Bool) (publicOffence : Bool) : Bool :=
  (cleric && otherSixthCommandmentOffence && publicOffence)

/-- Sufficient local test: fixing publicOffence = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherPublicSexualOffenceGround_blocked (cleric : Bool) (otherSixthCommandmentOffence : Bool) :
    otherPublicSexualOffenceGround cleric otherSixthCommandmentOffence false = false := by
  cases cleric <;> cases otherSixthCommandmentOffence <;> decide

end CanonLaw.BookVI.Canon1395
