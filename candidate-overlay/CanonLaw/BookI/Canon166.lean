import Std

namespace CanonLaw.BookI.Canon166

/- Canon 166: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: nullity threshold; independent §2 rescission route. -/
def nullityByOmission (overlookedMoreThanThird : Bool) (allOverlookedPresent : Bool) : Bool :=
  (overlookedMoreThanThird && (!allOverlookedPresent))

/-- Sufficient local test: fixing allOverlookedPresent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nullityByOmission_blocked (overlookedMoreThanThird : Bool) :
    nullityByOmission overlookedMoreThanThird true = false := by
  cases overlookedMoreThanThird <;> decide

/-- §2: rescind upon omitted person's qualifying request; three-day timing adjudicated. -/
def rescissionDuty (omitted : Bool) (absentBecauseOfOmission : Bool) (proven : Bool) (timelyRecourse : Bool) : Bool :=
  (omitted && absentBecauseOfOmission && proven && timelyRecourse)

/-- Sufficient local test: fixing timelyRecourse = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rescissionDuty_blocked (omitted : Bool) (absentBecauseOfOmission : Bool) (proven : Bool) :
    rescissionDuty omitted absentBecauseOfOmission proven false = false := by
  cases omitted <;> cases absentBecauseOfOmission <;> cases proven <;> decide

/-- §1: convoke all members, not just quorum. -/
def allElectorsConvocationDuty (presidesCollegeOrGroup : Bool) : Bool :=
  presidesCollegeOrGroup

/-- §1: valid personal convocation place. -/
def personalConvocationPlaceGate (personalNoticeRequired : Bool) (domicile : Bool) (quasiDomicile : Bool) (residence : Bool) : Bool :=
  (personalNoticeRequired && (domicile || quasiDomicile || residence))

/-- Sufficient local test: fixing personalNoticeRequired = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem personalConvocationPlaceGate_blocked (domicile : Bool) (quasiDomicile : Bool) (residence : Bool) :
    personalConvocationPlaceGate false domicile quasiDomicile residence = false := by
  cases domicile <;> cases quasiDomicile <;> cases residence <;> decide

/-- Sufficient local test: fixing personalNoticeRequired = true, residence = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem personalConvocationPlaceGate_sufficient (domicile : Bool) (quasiDomicile : Bool) :
    personalConvocationPlaceGate true domicile quasiDomicile true = true := by
  cases domicile <;> cases quasiDomicile <;> decide

/-- §2: omitted and absent alone does not nullify election within §3 threshold; rescission separate. -/
def omissionAloneNotNull (omittedAbsent : Bool) (exceedsOneThird : Bool) : Bool :=
  (omittedAbsent && (!exceedsOneThird))

/-- Sufficient local test: fixing exceedsOneThird = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem omissionAloneNotNull_blocked (omittedAbsent : Bool) :
    omissionAloneNotNull omittedAbsent true = false := by
  cases omittedAbsent <;> decide

end CanonLaw.BookI.Canon166
