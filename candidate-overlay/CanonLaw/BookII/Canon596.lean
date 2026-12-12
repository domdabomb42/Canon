import Std

namespace CanonLaw.BookII.Canon596

/- Canon 596: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: ecclesiastical governance power. -/
def governancePowerGate (superiorOrChapter : Bool) (clericalReligiousInstitute : Bool) (pontificalRight : Bool) : Bool :=
  (superiorOrChapter && clericalReligiousInstitute && pontificalRight)

/-- Sufficient local test: fixing pontificalRight = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem governancePowerGate_blocked (superiorOrChapter : Bool) (clericalReligiousInstitute : Bool) :
    governancePowerGate superiorOrChapter clericalReligiousInstitute false = false := by
  cases superiorOrChapter <;> cases clericalReligiousInstitute <;> decide

/-- [p1] Internal authority distinct from ecclesiastical governance power. -/
def internalInstitutePowerScope (instituteSuperiorOrChapter : Bool) (powerDefinedByLawAndConstitutions : Bool) : Bool :=
  (instituteSuperiorOrChapter && powerDefinedByLawAndConstitutions)

/-- Sufficient local test: fixing powerDefinedByLawAndConstitutions = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem internalInstitutePowerScope_blocked (instituteSuperiorOrChapter : Bool) :
    internalInstitutePowerScope instituteSuperiorOrChapter false = false := by
  cases instituteSuperiorOrChapter <;> decide

/-- [p3] Specified canons 131,133,137–144 apply to §1 power. -/
def governanceNormsExtension (institutePowerUnder596p1 : Bool) : Bool :=
  institutePowerUnder596p1

end CanonLaw.BookII.Canon596
