import CanonLaw.Stage5.LegislativeApplicability
import CanonLaw.Versions.Generated

namespace CanonLaw.Stage5.ApplicabilityTests

open CanonLaw.Stage5.LegislativeApplicability
open CanonLaw.Versions

def old : Version :=
  { key := "old", provision := "CIC:700:whole:all",
    effectiveDay := some 10, supersedes := [] }

def new : Version :=
  { key := "new", provision := "CIC:700:whole:all",
    effectiveDay := some 20, supersedes := ["old"] }

def undated : Version :=
  { key := "undated", provision := "CIC:700:whole:all",
    effectiveDay := none, supersedes := [] }

def base : Case where
  history := [old, new]
  provision := "CIC:700:whole:all"
  versionKey := "old"
  decisionDay := 10
  promulgation := .confirmed
  forceAtDecision := .confirmed
  temporalMatter := .confirmed
  personalScope := .confirmed
  reach := .universal
  universalScope := .confirmed
  particularScope := .unresolved
  legislativeCompetence := .confirmed
  exceptionClear := .confirmed
  dispensationClear := .confirmed
  precedenceClear := .confirmed

def particularCase : Case where
  history := base.history
  provision := base.provision
  versionKey := base.versionKey
  decisionDay := base.decisionDay
  promulgation := .confirmed
  forceAtDecision := .confirmed
  temporalMatter := .confirmed
  personalScope := .confirmed
  reach := .particular
  universalScope := .unresolved
  particularScope := .confirmed
  legislativeCompetence := .confirmed
  exceptionClear := .confirmed
  dispensationClear := .confirmed
  precedenceClear := .confirmed

def contestedCase : Case where
  history := base.history
  provision := base.provision
  versionKey := base.versionKey
  decisionDay := base.decisionDay
  promulgation := .confirmed
  forceAtDecision := .confirmed
  temporalMatter := .confirmed
  personalScope := .confirmed
  reach := .universal
  universalScope := .confirmed
  particularScope := .unresolved
  legislativeCompetence := .confirmed
  exceptionClear := .excluded
  dispensationClear := .confirmed
  precedenceClear := .contested

/-- Boundary day is inclusive in the recorded selector. -/
example : assess base = .confirmed := by decide
example : recordedVersion base.history base.provision 9 "old" = .unresolved := by decide
example : recordedVersion base.history base.provision 20 "old" = .excluded := by decide
example : recordedVersion base.history base.provision 20 "new" = .confirmed := by decide
example : recordedVersion [old, undated] base.provision 30 "old" = .unresolved := by decide
example : recordedVersion [old, { new with supersedes := [] }]
    base.provision 30 "new" = .unresolved := by decide

/-- A missing jurisdiction finding does not become a negative finding. -/
example : assess { base with universalScope := .unresolved } = .unresolved := by decide
example : assess { base with universalScope := .excluded } = .excluded := by decide
example : assess { base with reach := .particular } = .unresolved := by decide
example : assess particularCase = .confirmed := by decide

/-- A contested precedence claim remains visible despite another exclusion. -/
example : assess contestedCase = .contested := by decide
example : assess { base with dispensationClear := .excluded } = .excluded := by decide
example : assess { base with legislativeCompetence := .unresolved } = .unresolved := by decide
example : assess { base with temporalMatter := .excluded } = .excluded := by decide

/-- The generated registry is tested at both recorded c.700 boundaries.
These are registry outcomes, not independent law-in-force certificates. -/
example : recordedVersion CanonLaw.VersionData.history "CIC:700:whole:all"
    738200 "CIC:700:whole:competentias_2022" = .unresolved := by decide
example : recordedVersion CanonLaw.VersionData.history "CIC:700:whole:all"
    738201 "CIC:700:whole:competentias_2022" = .confirmed := by decide
example : recordedVersion CanonLaw.VersionData.history "CIC:700:whole:all"
    738646 "CIC:700:whole:competentias_2022" = .confirmed := by decide
example : recordedVersion CanonLaw.VersionData.history "CIC:700:whole:all"
    738647 "CIC:700:whole:expedit_2023" = .confirmed := by decide
example : recordedVersion CanonLaw.VersionData.history "CIC:700:whole:all"
    738647 "CIC:700:whole:competentias_2022" = .excluded := by decide

end CanonLaw.Stage5.ApplicabilityTests
