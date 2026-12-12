import Std

namespace CanonLaw.BookVI.Canon1357

/- Canon 1357: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: exceptional remission with subsequent recourse duty. -/
def confessorExceptionalRemissionGate (confessor : Bool) (sacramentalForum : Bool) (undeclaredAutomaticExcommunicationOrInterdict : Bool) (graveSinWaitDifficult : Bool) : Bool :=
  (confessor && sacramentalForum && undeclaredAutomaticExcommunicationOrInterdict && graveSinWaitDifficult)

/-- Sufficient local test: fixing graveSinWaitDifficult = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem confessorExceptionalRemissionGate_blocked (confessor : Bool) (sacramentalForum : Bool) (undeclaredAutomaticExcommunicationOrInterdict : Bool) :
    confessorExceptionalRemissionGate confessor sacramentalForum undeclaredAutomaticExcommunicationOrInterdict false = false := by
  cases confessor <;> cases sacramentalForum <;> cases undeclaredAutomaticExcommunicationOrInterdict <;> decide

/-- Recourse within one month, comply with instructions, penance and required reparation; unnamed through confessor allowed. -/
def exceptionalRecourseDuty (exceptionalRemissionGranted : Bool) : Bool :=
  exceptionalRemissionGranted

/-- Ground for reincurrence under §2; general liability and other noncompliance separately assessed. -/
def recourseDeadlineMissed (exceptionalRemissionGranted : Bool) (timelyRecourse : Bool) : Bool :=
  (exceptionalRemissionGranted && (!timelyRecourse))

/-- Sufficient local test: fixing timelyRecourse = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem recourseDeadlineMissed_blocked (exceptionalRemissionGranted : Bool) :
    recourseDeadlineMissed exceptionalRemissionGranted true = false := by
  cases exceptionalRemissionGranted <;> decide

/-- Recourse duty starts when danger ends. -/
def postDangerRecourseDuty (remissionUnder976 : Bool) (imposedDeclaredOrReservedCensure : Bool) (dangerCeased : Bool) : Bool :=
  (remissionUnder976 && imposedDeclaredOrReservedCensure && dangerCeased)

/-- Sufficient local test: fixing dangerCeased = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem postDangerRecourseDuty_blocked (remissionUnder976 : Bool) (imposedDeclaredOrReservedCensure : Bool) :
    postDangerRecourseDuty remissionUnder976 imposedDeclaredOrReservedCensure false = false := by
  cases remissionUnder976 <;> cases imposedDeclaredOrReservedCensure <;> decide

end CanonLaw.BookVI.Canon1357
