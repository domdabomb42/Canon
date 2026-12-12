import Std

namespace CanonLaw.BookIV.Canon1079

/- Canon 1079: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: urgent danger-of-death authority for ecclesiastical impediments. -/
def deathDispensationGate (urgentDangerDeath : Bool) (localOrdinary : Bool) (subjectOrPresent : Bool) (ecclesiasticalImpediment : Bool) (notPresbyterateImpediment : Bool) : Bool :=
  (urgentDangerDeath && localOrdinary && subjectOrPresent && ecclesiasticalImpediment && notPresbyterateImpediment)

/-- Sufficient local test: fixing notPresbyterateImpediment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deathDispensationGate_blocked (urgentDangerDeath : Bool) (localOrdinary : Bool) (subjectOrPresent : Bool) (ecclesiasticalImpediment : Bool) :
    deathDispensationGate urgentDangerDeath localOrdinary subjectOrPresent ecclesiasticalImpediment false = false := by
  cases urgentDangerDeath <;> cases localOrdinary <;> cases subjectOrPresent <;> cases ecclesiasticalImpediment <;> decide

/-- p2: Exceptional substitute competence. -/
def inaccessibleOrdinaryDeathDispensationGate (urgentDeathDanger : Bool) (ordinaryInaccessible : Bool) (authorizedMinister : Bool) (ecclesiasticalImpedimentOrForm : Bool) (presbyterateImpediment : Bool) : Bool :=
  (urgentDeathDanger && ordinaryInaccessible && authorizedMinister && ecclesiasticalImpedimentOrForm && (!presbyterateImpediment))

/-- Sufficient local test: fixing presbyterateImpediment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem inaccessibleOrdinaryDeathDispensationGate_blocked (urgentDeathDanger : Bool) (ordinaryInaccessible : Bool) (authorizedMinister : Bool) (ecclesiasticalImpedimentOrForm : Bool) :
    inaccessibleOrdinaryDeathDispensationGate urgentDeathDanger ordinaryInaccessible authorizedMinister ecclesiasticalImpedimentOrForm true = false := by
  cases urgentDeathDanger <;> cases ordinaryInaccessible <;> cases authorizedMinister <;> cases ecclesiasticalImpedimentOrForm <;> decide

/-- p3: Confessor internal forum route; no general external forum competence. -/
def confessorDeathOccultDispensationGate (confessor : Bool) (deathDanger : Bool) (occultImpediment : Bool) (internalForum : Bool) : Bool :=
  (confessor && deathDanger && occultImpediment && internalForum)

/-- Sufficient local test: fixing internalForum = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem confessorDeathOccultDispensationGate_blocked (confessor : Bool) (deathDanger : Bool) (occultImpediment : Bool) :
    confessorDeathOccultDispensationGate confessor deathDanger occultImpediment false = false := by
  cases confessor <;> cases deathDanger <;> cases occultImpediment <;> decide

/-- p4: Textual classification; modern communication analogy unresolved. -/
def telephoneOnlyInaccessibility (onlyTelegraphOrTelephoneAccess : Bool) : Bool :=
  onlyTelegraphOrTelephoneAccess

/-- Competence to dispense canonical form in urgent death danger. -/
def deathCanonicalFormDispensationGate (urgentDangerDeath : Bool) (localOrdinary : Bool) (subjectOrPresent : Bool) : Bool :=
  (urgentDangerDeath && localOrdinary && subjectOrPresent)

/-- Sufficient local test: fixing subjectOrPresent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deathCanonicalFormDispensationGate_blocked (urgentDangerDeath : Bool) (localOrdinary : Bool) :
    deathCanonicalFormDispensationGate urgentDangerDeath localOrdinary false = false := by
  cases urgentDangerDeath <;> cases localOrdinary <;> decide

end CanonLaw.BookIV.Canon1079
