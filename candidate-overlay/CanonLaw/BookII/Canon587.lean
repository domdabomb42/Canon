import Std

namespace CanonLaw.BookII.Canon587

/- Canon 587: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: consent requirement. -/
def constitutionChangeGate (constitutionalChange : Bool) (competentEcclesiasticalConsent : Bool) : Bool :=
  (constitutionalChange && competentEcclesiasticalConsent)

/-- Sufficient local test: fixing competentEcclesiasticalConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem constitutionChangeGate_blocked (constitutionalChange : Bool) :
    constitutionChangeGate constitutionalChange false = false := by
  cases constitutionalChange <;> decide

/-- [p1] Governance, discipline, incorporation, formation, sacred bonds and patrimony. -/
def fundamentalCodeContentDuty (institute : Bool) : Bool :=
  institute

/-- [p3] Join spiritual and juridic elements and avoid unnecessary norms. -/
def fundamentalCodeIntegrationDuty (fundamentalCode : Bool) : Bool :=
  fundamentalCode

/-- [p4] Review/adapt secondary codes, not constitutional change without consent. -/
def secondaryNormsAdaptationGate (competentInstituteAuthority : Bool) (secondaryNorms : Bool) : Bool :=
  (competentInstituteAuthority && secondaryNorms)

/-- Sufficient local test: fixing secondaryNorms = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secondaryNormsAdaptationGate_blocked (competentInstituteAuthority : Bool) :
    secondaryNormsAdaptationGate competentInstituteAuthority false = false := by
  cases competentInstituteAuthority <;> decide

end CanonLaw.BookII.Canon587
