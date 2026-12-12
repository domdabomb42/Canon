import Std

namespace CanonLaw.BookVII.Canon1596

/- Canon 1596: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §§1–2: intervention gate. -/
def thirdPartyInterventionGate (interestShown : Bool) (libellusBeforeConclusion : Bool) : Bool :=
  (interestShown && libellusBeforeConclusion)

/-- Sufficient local test: fixing libellusBeforeConclusion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem thirdPartyInterventionGate_blocked (interestShown : Bool) :
    thirdPartyInterventionGate interestShown false = false := by
  cases interestShown <;> decide

/-- p2: Conditions for admission. -/
def interventionPetitionGate (beforeConclusion : Bool) (libellusSubmitted : Bool) (rightToInterveneShown : Bool) : Bool :=
  (beforeConclusion && libellusSubmitted && rightToInterveneShown)

/-- Sufficient local test: fixing rightToInterveneShown = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interventionPetitionGate_blocked (beforeConclusion : Bool) (libellusSubmitted : Bool) :
    interventionPetitionGate beforeConclusion libellusSubmitted false = false := by
  cases beforeConclusion <;> cases libellusSubmitted <;> decide

/-- p3: Admit at existing procedural stage; brief peremptory proof time if applicable. -/
def interventionCurrentStageDuty (interventionAdmitted : Bool) : Bool :=
  interventionAdmitted

/-- Any instance, distinct from §2 libellus timing and 1729 first-grade restriction. -/
def interventionInterestRoleGate (interest : Bool) (principalRightsDefense : Bool) (accessoryHelp : Bool) : Bool :=
  (interest && (principalRightsDefense || accessoryHelp))

/-- Sufficient local test: fixing interest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interventionInterestRoleGate_blocked (principalRightsDefense : Bool) (accessoryHelp : Bool) :
    interventionInterestRoleGate false principalRightsDefense accessoryHelp = false := by
  cases principalRightsDefense <;> cases accessoryHelp <;> decide

/-- Sufficient local test: fixing interest = true, accessoryHelp = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interventionInterestRoleGate_sufficient (principalRightsDefense : Bool) :
    interventionInterestRoleGate true principalRightsDefense true = true := by
  cases principalRightsDefense <;> decide

end CanonLaw.BookVII.Canon1596
