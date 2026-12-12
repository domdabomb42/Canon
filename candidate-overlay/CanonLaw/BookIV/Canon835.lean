import Std

namespace CanonLaw.BookIV.Canon835

/- Canon 835: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: episcopal sanctifying office. -/
def bishopSanctifyingOffice (bishop : Bool) : Bool :=
  bishop

/-- §2: presbyteral function in context. -/
def presbyterSanctifyingOffice (presbyter : Bool) (underEpiscopalAuthority : Bool) : Bool :=
  (presbyter && underEpiscopalAuthority)

/-- Sufficient local test: fixing underEpiscopalAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presbyterSanctifyingOffice_blocked (presbyter : Bool) :
    presbyterSanctifyingOffice presbyter false = false := by
  cases presbyter <;> decide

/-- §3: liturgical participation within law. -/
def deaconLiturgicalPart (deacon : Bool) (accordingToLaw : Bool) : Bool :=
  (deacon && accordingToLaw)

/-- Sufficient local test: fixing accordingToLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deaconLiturgicalPart_blocked (deacon : Bool) :
    deaconLiturgicalPart deacon false = false := by
  cases deacon <;> decide

/-- §4: distinct participation of other faithful. -/
def faithfulActiveParticipation (otherFaithful : Bool) (liturgicalCelebration : Bool) : Bool :=
  (otherFaithful && liturgicalCelebration)

/-- Sufficient local test: fixing liturgicalCelebration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem faithfulActiveParticipation_blocked (otherFaithful : Bool) :
    faithfulActiveParticipation otherFaithful false = false := by
  cases otherFaithful <;> decide

/-- §4: special parental participation. -/
def parentSanctifyingRole (parent : Bool) (christianFamilyLifeOrEducation : Bool) : Bool :=
  (parent && christianFamilyLifeOrEducation)

/-- Sufficient local test: fixing christianFamilyLifeOrEducation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parentSanctifyingRole_blocked (parent : Bool) :
    parentSanctifyingRole parent false = false := by
  cases parent <;> decide

end CanonLaw.BookIV.Canon835
