import Std

namespace CanonLaw.BookIV.Canon952

/- Canon 952: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: freely offered larger amount may be accepted. -/
def largerOfferingGate (freelyOffered : Bool) (notSolicited : Bool) : Bool :=
  (freelyOffered && notSolicited)

/-- Sufficient local test: fixing notSolicited = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem largerOfferingGate_blocked (freelyOffered : Bool) :
    largerOfferingGate freelyOffered false = false := by
  cases freelyOffered <;> decide

/-- p2: Fallback custom. -/
def localCustomOfferingNorm (noProvincialDecree : Bool) (diocesanCustomInForce : Bool) : Bool :=
  (noProvincialDecree && diocesanCustomInForce)

/-- Sufficient local test: fixing diocesanCustomInForce = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem localCustomOfferingNorm_blocked (noProvincialDecree : Bool) :
    localCustomOfferingNorm noProvincialDecree false = false := by
  cases noProvincialDecree <;> decide

/-- p3: Same offering norm applies to religious. -/
def religiousOfferingNormDuty (religiousInstituteMember : Bool) (decreeOrCustomApplicable : Bool) : Bool :=
  (religiousInstituteMember && decreeOrCustomApplicable)

/-- Sufficient local test: fixing decreeOrCustomApplicable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousOfferingNormDuty_blocked (religiousInstituteMember : Bool) :
    religiousOfferingNormDuty religiousInstituteMember false = false := by
  cases religiousInstituteMember <;> decide

/-- Determine provincial amount by decree. -/
def provinceOfferingDecreeCompetence (provincialCouncil : Bool) (provincialBishopsMeeting : Bool) : Bool :=
  (provincialCouncil || provincialBishopsMeeting)

/-- Sufficient local test: fixing provincialBishopsMeeting = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provinceOfferingDecreeCompetence_sufficient (provincialCouncil : Bool) :
    provinceOfferingDecreeCompetence provincialCouncil true = true := by
  cases provincialCouncil <;> decide

/-- No solicitation above defined amount. -/
def largerSolicitationBar (priest : Bool) (seeksAboveDefinedAmount : Bool) : Bool :=
  (priest && seeksAboveDefinedAmount)

/-- Sufficient local test: fixing seeksAboveDefinedAmount = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem largerSolicitationBar_blocked (priest : Bool) :
    largerSolicitationBar priest false = false := by
  cases priest <;> decide

/-- Freely given larger or smaller offering can be accepted. -/
def voluntaryDifferentOfferingPermission (voluntary : Bool) (aboveDefinedAmount : Bool) (belowDefinedAmount : Bool) : Bool :=
  (voluntary && (aboveDefinedAmount || belowDefinedAmount))

/-- Sufficient local test: fixing voluntary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem voluntaryDifferentOfferingPermission_blocked (aboveDefinedAmount : Bool) (belowDefinedAmount : Bool) :
    voluntaryDifferentOfferingPermission false aboveDefinedAmount belowDefinedAmount = false := by
  cases aboveDefinedAmount <;> cases belowDefinedAmount <;> decide

/-- Sufficient local test: fixing voluntary = true, belowDefinedAmount = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem voluntaryDifferentOfferingPermission_sufficient (aboveDefinedAmount : Bool) :
    voluntaryDifferentOfferingPermission true aboveDefinedAmount true = true := by
  cases aboveDefinedAmount <;> decide

end CanonLaw.BookIV.Canon952
