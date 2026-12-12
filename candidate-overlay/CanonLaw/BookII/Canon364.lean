import Std

namespace CanonLaw.BookII.Canon364

/- Canon 364: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 4: transmission of candidates and information process. -/
def bishopNominationTransmissionDuty (pontificalLegate : Bool) (withinJurisdiction : Bool) (nominationProcess : Bool) : Bool :=
  (pontificalLegate && withinJurisdiction && nominationProcess)

/-- Sufficient local test: fixing nominationProcess = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopNominationTransmissionDuty_blocked (pontificalLegate : Bool) (withinJurisdiction : Bool) :
    bishopNominationTransmissionDuty pontificalLegate withinJurisdiction false = false := by
  cases pontificalLegate <;> cases withinJurisdiction <;> decide

/-- [maini1] Report local church circumstances and pastoral matters to Apostolic See. -/
def legateReportingDuty (papalLegate : Bool) (withinJurisdiction : Bool) : Bool :=
  (papalLegate && withinJurisdiction)

/-- Sufficient local test: fixing withinJurisdiction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateReportingDuty_blocked (papalLegate : Bool) :
    legateReportingDuty papalLegate false = false := by
  cases papalLegate <;> decide

/-- [maini2] Assist bishops while respecting legitimate episcopal power. -/
def legateBishopAssistanceDuty (papalLegate : Bool) (withinJurisdiction : Bool) : Bool :=
  (papalLegate && withinJurisdiction)

/-- Sufficient local test: fixing withinJurisdiction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateBishopAssistanceDuty_blocked (papalLegate : Bool) :
    legateBishopAssistanceDuty papalLegate false = false := by
  cases papalLegate <;> decide

/-- [maini3] Maintain relations and assist conference. -/
def legateConferenceCooperationDuty (papalLegate : Bool) (withinJurisdiction : Bool) : Bool :=
  (papalLegate && withinJurisdiction)

/-- Sufficient local test: fixing withinJurisdiction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateConferenceCooperationDuty_blocked (papalLegate : Bool) :
    legateConferenceCooperationDuty papalLegate false = false := by
  cases papalLegate <;> decide

/-- [maini5] Foster development and cooperation of peoples. -/
def legatePeoplesCooperationDuty (papalLegate : Bool) (withinJurisdiction : Bool) : Bool :=
  (papalLegate && withinJurisdiction)

/-- Sufficient local test: fixing withinJurisdiction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legatePeoplesCooperationDuty_blocked (papalLegate : Bool) :
    legatePeoplesCooperationDuty papalLegate false = false := by
  cases papalLegate <;> decide

/-- [maini6] Collaborate with bishops in ecumenical and interreligious relations. -/
def legateInterreligiousCooperationDuty (papalLegate : Bool) (withinJurisdiction : Bool) : Bool :=
  (papalLegate && withinJurisdiction)

/-- Sufficient local test: fixing withinJurisdiction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateInterreligiousCooperationDuty_blocked (papalLegate : Bool) :
    legateInterreligiousCooperationDuty papalLegate false = false := by
  cases papalLegate <;> decide

/-- [maini7] Protect mission before civil authorities in cooperation with bishops. -/
def legateCivilMissionDefenseDuty (papalLegate : Bool) (withinJurisdiction : Bool) : Bool :=
  (papalLegate && withinJurisdiction)

/-- Sufficient local test: fixing withinJurisdiction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateCivilMissionDefenseDuty_blocked (papalLegate : Bool) :
    legateCivilMissionDefenseDuty papalLegate false = false := by
  cases papalLegate <;> decide

/-- [maini8] Exercise additional faculties and mandates. -/
def legateMandateExecutionDuty (papalLegate : Bool) (apostolicMandate : Bool) : Bool :=
  (papalLegate && apostolicMandate)

/-- Sufficient local test: fixing apostolicMandate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem legateMandateExecutionDuty_blocked (papalLegate : Bool) :
    legateMandateExecutionDuty papalLegate false = false := by
  cases papalLegate <;> decide

end CanonLaw.BookII.Canon364
