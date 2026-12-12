import Std

namespace CanonLaw.BookIV.Canon924

/- Canon 924: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- §§2–3: necessary matter classification, not complete validity model. -/
def matterGate (wheatBread : Bool) (naturalGrapeWine : Bool) (uncorruptedMatter : Bool) : Bool :=
  (wheatBread && naturalGrapeWine && uncorruptedMatter)

/-- Sufficient local test: fixing uncorruptedMatter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem matterGate_blocked (wheatBread : Bool) (naturalGrapeWine : Bool) :
    matterGate wheatBread naturalGrapeWine false = false := by
  cases wheatBread <;> cases naturalGrapeWine <;> decide

/-- p1: Ritual matter prescription distinct from minimum validity. -/
def eucharisticSpeciesRequirement (bread : Bool) (wine : Bool) (smallWaterMix : Bool) : Bool :=
  (bread && wine && smallWaterMix)

/-- Sufficient local test: fixing smallWaterMix = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem eucharisticSpeciesRequirement_blocked (bread : Bool) (wine : Bool) :
    eucharisticSpeciesRequirement bread wine false = false := by
  cases bread <;> cases wine <;> decide

/-- p3: Wine prescription. -/
def naturalWineRequirement (naturalGrapeWine : Bool) (uncorrupted : Bool) : Bool :=
  (naturalGrapeWine && uncorrupted)

/-- Sufficient local test: fixing uncorrupted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem naturalWineRequirement_blocked (naturalGrapeWine : Bool) :
    naturalWineRequirement naturalGrapeWine false = false := by
  cases naturalGrapeWine <;> decide

/-- Bread-specific ritual requirement, distinct from wine and water prescription. -/
def eucharisticBreadPrescription (onlyWheat : Bool) (recentlyMade : Bool) (noSpoilageRisk : Bool) : Bool :=
  (onlyWheat && recentlyMade && noSpoilageRisk)

/-- Sufficient local test: fixing noSpoilageRisk = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem eucharisticBreadPrescription_blocked (onlyWheat : Bool) (recentlyMade : Bool) :
    eucharisticBreadPrescription onlyWheat recentlyMade false = false := by
  cases onlyWheat <;> cases recentlyMade <;> decide

end CanonLaw.BookIV.Canon924
