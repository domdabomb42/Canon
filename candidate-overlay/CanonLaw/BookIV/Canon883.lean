import Std

namespace CanonLaw.BookIV.Canon883

/- Canon 883: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 3: any priest has confirmation faculty for one in danger of death. -/
def deathFaculty (priest : Bool) (dangerOfDeath : Bool) : Bool :=
  (priest && dangerOfDeath)

/-- Sufficient local test: fixing dangerOfDeath = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deathFaculty_blocked (priest : Bool) :
    deathFaculty priest false = false := by
  cases priest <;> decide

/-- maini1: Faculty by law for equivalent ordinary within jurisdiction. -/
def equivalentOrdinaryFaculty (equivalentInLaw : Bool) (withinJurisdiction : Bool) : Bool :=
  (equivalentInLaw && withinJurisdiction)

/-- Sufficient local test: fixing withinJurisdiction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem equivalentOrdinaryFaculty_blocked (equivalentInLaw : Bool) :
    equivalentOrdinaryFaculty equivalentInLaw false = false := by
  cases equivalentInLaw <;> decide

/-- maini2: Person-specific statutory faculty. -/
def initiatingPresbyterFaculty (presbyter : Bool) (officeOrBishopMandate : Bool) (baptizesPastInfancyOrReceivesFullCommunion : Bool) (sameRecipient : Bool) : Bool :=
  (presbyter && officeOrBishopMandate && baptizesPastInfancyOrReceivesFullCommunion && sameRecipient)

/-- Sufficient local test: fixing sameRecipient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem initiatingPresbyterFaculty_blocked (presbyter : Bool) (officeOrBishopMandate : Bool) (baptizesPastInfancyOrReceivesFullCommunion : Bool) :
    initiatingPresbyterFaculty presbyter officeOrBishopMandate baptizesPastInfancyOrReceivesFullCommunion false = false := by
  cases presbyter <;> cases officeOrBishopMandate <;> cases baptizesPastInfancyOrReceivesFullCommunion <;> decide

end CanonLaw.BookIV.Canon883
