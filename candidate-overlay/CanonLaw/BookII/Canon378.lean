import Std

namespace CanonLaw.BookII.Canon378

/- Canon 378: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 nn.3–4: minimum age and presbyteral service, not sufficient suitability. -/
def minimumAgeAndService (age : Nat) (priestYears : Nat) : Bool :=
  ((decide (age ≥ 35)) && (decide (priestYears ≥ 5)))

/-- §1: classified qualifications; definitive judgment remains with Holy See. -/
def suitabilityGate (age : Nat) (priestYears : Nat) (virtues : Bool) (goodReputation : Bool) (approvedDegreeOrExpertise : Bool) : Bool :=
  ((decide (age ≥ 35)) && (decide (priestYears ≥ 5)) && virtues && goodReputation && approvedDegreeOrExpertise)

/-- [p1i1] Personal qualities for candidacy. -/
def episcopalVirtuesQualification (firmFaith : Bool) (goodMorals : Bool) (piety : Bool) (zeal : Bool) (wisdomPrudence : Bool) (humanVirtues : Bool) (officeAptitude : Bool) : Bool :=
  (firmFaith && goodMorals && piety && zeal && wisdomPrudence && humanVirtues && officeAptitude)

/-- Sufficient local test: fixing officeAptitude = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem episcopalVirtuesQualification_blocked (firmFaith : Bool) (goodMorals : Bool) (piety : Bool) (zeal : Bool) (wisdomPrudence : Bool) (humanVirtues : Bool) :
    episcopalVirtuesQualification firmFaith goodMorals piety zeal wisdomPrudence humanVirtues false = false := by
  cases firmFaith <;> cases goodMorals <;> cases piety <;> cases zeal <;> cases wisdomPrudence <;> cases humanVirtues <;> decide

/-- [p1i2] Good reputation qualification. -/
def episcopalReputationQualification (goodReputation : Bool) : Bool :=
  goodReputation

/-- [p1i3] Minimum age, not appointment. -/
def episcopalAgeQualification (age : Nat) : Bool :=
  (decide (age ≥ 35))

/-- [p1i4] Minimum presbyteral service. -/
def episcopalPriestlyServiceQualification (presbyterYears : Nat) : Bool :=
  (decide (presbyterYears ≥ 5))

/-- [p1i5] Doctorate or licentiate in Scripture, theology or canon law from approved institute, or real expertise. -/
def episcopalEducationQualification (approvedInstitutionDegree : Bool) (genuineExpertise : Bool) : Bool :=
  (approvedInstitutionDegree || genuineExpertise)

/-- Sufficient local test: fixing genuineExpertise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem episcopalEducationQualification_sufficient (approvedInstitutionDegree : Bool) :
    episcopalEducationQualification approvedInstitutionDegree true = true := by
  cases approvedInstitutionDegree <;> decide

/-- [p2] Definitive suitability judgment reserved to Apostolic See. -/
def episcopalFinalSuitabilityCompetence (apostolicSee : Bool) : Bool :=
  apostolicSee

end CanonLaw.BookII.Canon378
