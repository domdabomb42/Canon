import Std

namespace CanonLaw.BookII.Canon530

/- Canon 530: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 1: especially entrusted function, not exclusive sacramental validity. -/
def baptismEntrustedFunction (pastor : Bool) (entrustedParish : Bool) : Bool :=
  (pastor && entrustedParish)

/-- Sufficient local test: fixing entrustedParish = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem baptismEntrustedFunction_blocked (pastor : Bool) :
    baptismEntrustedFunction pastor false = false := by
  cases pastor <;> decide

/-- Funerals specially entrusted, not exclusive validity condition. -/
def funeralEntrustedFunction (pastor : Bool) (entrustedParish : Bool) : Bool :=
  (pastor && entrustedParish)

/-- Sufficient local test: fixing entrustedParish = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem funeralEntrustedFunction_blocked (pastor : Bool) :
    funeralEntrustedFunction pastor false = false := by
  cases pastor <;> decide

/-- Marriage assistance and nuptial blessing specially entrusted; c.1108 competence separate. -/
def marriageAssistanceEntrustedFunction (pastor : Bool) (entrustedParish : Bool) : Bool :=
  (pastor && entrustedParish)

/-- Sufficient local test: fixing entrustedParish = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem marriageAssistanceEntrustedFunction_blocked (pastor : Bool) :
    marriageAssistanceEntrustedFunction pastor false = false := by
  cases pastor <;> decide

/-- Solemn Sunday and holy-day Eucharistic celebration specially entrusted. -/
def eucharisticSundayEntrustedFunction (pastor : Bool) (entrustedParish : Bool) : Bool :=
  (pastor && entrustedParish)

/-- Sufficient local test: fixing entrustedParish = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem eucharisticSundayEntrustedFunction_blocked (pastor : Bool) :
    eucharisticSundayEntrustedFunction pastor false = false := by
  cases pastor <;> decide

/-- Confirmation for those in danger of death, subject to c.883 n.3. -/
def deathDangerConfirmationEntrustedFunction (pastor : Bool) (entrustedParish : Bool) (dangerOfDeath : Bool) : Bool :=
  (pastor && entrustedParish && dangerOfDeath)

/-- Sufficient local test: fixing dangerOfDeath = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deathDangerConfirmationEntrustedFunction_blocked (pastor : Bool) (entrustedParish : Bool) :
    deathDangerConfirmationEntrustedFunction pastor entrustedParish false = false := by
  cases pastor <;> cases entrustedParish <;> decide

/-- Viaticum, anointing subject to c.1003 §§2–3, apostolic blessing. -/
def viaticumAnointingBlessingEntrustedFunction (pastor : Bool) (entrustedParish : Bool) : Bool :=
  (pastor && entrustedParish)

/-- Sufficient local test: fixing entrustedParish = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem viaticumAnointingBlessingEntrustedFunction_blocked (pastor : Bool) :
    viaticumAnointingBlessingEntrustedFunction pastor false = false := by
  cases pastor <;> decide

/-- Easter font blessing, outdoor processions and solemn blessings outside church. -/
def fontProcessionBlessingsEntrustedFunction (pastor : Bool) (entrustedParish : Bool) : Bool :=
  (pastor && entrustedParish)

/-- Sufficient local test: fixing entrustedParish = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fontProcessionBlessingsEntrustedFunction_blocked (pastor : Bool) :
    fontProcessionBlessingsEntrustedFunction pastor false = false := by
  cases pastor <;> decide

end CanonLaw.BookII.Canon530
