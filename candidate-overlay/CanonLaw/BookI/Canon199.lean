import Std

namespace CanonLaw.BookI.Canon199

/- Canon 199: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann197-199_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Seven statutory categories excluded from prescription. -/
def excludedPrescription (divineRights : Bool) (apostolicPrivilegeOnly : Bool) (spiritualLife : Bool) (certainTerritoryBoundary : Bool) (massOfferings : Bool) (sacredOrderOffice : Bool) (visitationObedienceExclusion : Bool) : Bool :=
  (divineRights || apostolicPrivilegeOnly || spiritualLife || certainTerritoryBoundary || massOfferings || sacredOrderOffice || visitationObedienceExclusion)

/-- Sufficient local test: fixing visitationObedienceExclusion = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem excludedPrescription_sufficient (divineRights : Bool) (apostolicPrivilegeOnly : Bool) (spiritualLife : Bool) (certainTerritoryBoundary : Bool) (massOfferings : Bool) (sacredOrderOffice : Bool) :
    excludedPrescription divineRights apostolicPrivilegeOnly spiritualLife certainTerritoryBoundary massOfferings sacredOrderOffice true = true := by
  cases divineRights <;> cases apostolicPrivilegeOnly <;> cases spiritualLife <;> cases certainTerritoryBoundary <;> cases massOfferings <;> cases sacredOrderOffice <;> decide

/-- n.1: not subject to prescription. -/
def divineRightsExcluded (divineNaturalOrPositiveRightsOrDuties : Bool) : Bool :=
  divineNaturalOrPositiveRightsOrDuties

/-- n.2: not subject to prescription. -/
def apostolicOnlyRightsExcluded (rightOnlyByApostolicPrivilege : Bool) : Bool :=
  rightOnlyByApostolicPrivilege

/-- n.3: not subject to prescription. -/
def spiritualLifeExcluded (directSpiritualLifeRightsOrDuties : Bool) : Bool :=
  directSpiritualLifeRightsOrDuties

/-- n.4: not subject to prescription. -/
def certainBoundariesExcluded (certainUndoubtedEcclesiasticalBoundaries : Bool) : Bool :=
  certainUndoubtedEcclesiasticalBoundaries

/-- n.5: not subject to prescription. -/
def massObligationsExcluded (massOfferingsOrObligations : Bool) : Bool :=
  massOfferingsOrObligations

/-- n.6: not subject to prescription. -/
def sacredOfficeProvisionExcluded (officeProvisionRequiresSacredOrder : Bool) : Bool :=
  officeProvisionRequiresSacredOrder

/-- n.7: cannot prescribe so as to eliminate all ecclesiastical visitation/obedience. -/
def visitationObedienceExcluded (visitationOrObedience : Bool) (eliminatesAllAuthority : Bool) : Bool :=
  (visitationOrObedience && eliminatesAllAuthority)

/-- Sufficient local test: fixing eliminatesAllAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem visitationObedienceExcluded_blocked (visitationOrObedience : Bool) :
    visitationObedienceExcluded visitationOrObedience false = false := by
  cases visitationOrObedience <;> decide

end CanonLaw.BookI.Canon199
