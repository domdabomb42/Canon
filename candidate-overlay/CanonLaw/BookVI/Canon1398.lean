import Std

namespace CanonLaw.BookVI.Canon1398

/- Canon 1398: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: deprivation and other just penalties; safeguarding not reducible to this predicate. -/
def protectedPersonOffenceGround (cleric : Bool) (adjudicatedOffenceUnderParagraph1 : Bool) : Bool :=
  (cleric && adjudicatedOffenceUnderParagraph1)

/-- Sufficient local test: fixing adjudicatedOffenceUnderParagraph1 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem protectedPersonOffenceGround_blocked (cleric : Bool) :
    protectedPersonOffenceGround cleric false = false := by
  cases cleric <;> decide

/-- Specific protected-person offence ground; classifications supplied. -/
def protectedPersonSexualOffenceGround (cleric : Bool) (protectedMinorOrEquivalent : Bool) (adjudicatedSixthCommandmentOffenceWithPerson : Bool) : Bool :=
  (cleric && protectedMinorOrEquivalent && adjudicatedSixthCommandmentOffenceWithPerson)

/-- Sufficient local test: fixing adjudicatedSixthCommandmentOffenceWithPerson = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem protectedPersonSexualOffenceGround_blocked (cleric : Bool) (protectedMinorOrEquivalent : Bool) :
    protectedPersonSexualOffenceGround cleric protectedMinorOrEquivalent false = false := by
  cases cleric <;> cases protectedMinorOrEquivalent <;> decide

/-- Specific exploitation ground; no factual inference about a real person. -/
def protectedPersonExploitationGround (cleric : Bool) (protectedMinorOrEquivalent : Bool) (adjudicatedExploitativeInducement : Bool) : Bool :=
  (cleric && protectedMinorOrEquivalent && adjudicatedExploitativeInducement)

/-- Sufficient local test: fixing adjudicatedExploitativeInducement = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem protectedPersonExploitationGround_blocked (cleric : Bool) (protectedMinorOrEquivalent : Bool) :
    protectedPersonExploitationGround cleric protectedMinorOrEquivalent false = false := by
  cases cleric <;> cases protectedMinorOrEquivalent <;> decide

/-- Specific prohibited-image offence ground. -/
def prohibitedImageOffenceGround (cleric : Bool) (protectedImageOfMinorOrHabituallyImpairedReason : Bool) (adjudicatedImmoralAcquisitionRetentionExhibitionDistribution : Bool) : Bool :=
  (cleric && protectedImageOfMinorOrHabituallyImpairedReason && adjudicatedImmoralAcquisitionRetentionExhibitionDistribution)

/-- Sufficient local test: fixing adjudicatedImmoralAcquisitionRetentionExhibitionDistribution = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem prohibitedImageOffenceGround_blocked (cleric : Bool) (protectedImageOfMinorOrHabituallyImpairedReason : Bool) :
    prohibitedImageOffenceGround cleric protectedImageOfMinorOrHabituallyImpairedReason false = false := by
  cases cleric <;> cases protectedImageOfMinorOrHabituallyImpairedReason <;> decide

/-- Covered subject categories independent of clerical status; sanctions under 1336 §§2–4 plus others by gravity. -/
def nonClericOrOtherCoveredSubjectGround (instituteOrSocietyMember : Bool) (faithfulWithDignityOfficeOrFunction : Bool) (offence1398p1Or1395p3 : Bool) : Bool :=
  ((instituteOrSocietyMember || faithfulWithDignityOfficeOrFunction) && offence1398p1Or1395p3)

/-- Sufficient local test: fixing offence1398p1Or1395p3 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonClericOrOtherCoveredSubjectGround_blocked (instituteOrSocietyMember : Bool) (faithfulWithDignityOfficeOrFunction : Bool) :
    nonClericOrOtherCoveredSubjectGround instituteOrSocietyMember faithfulWithDignityOfficeOrFunction false = false := by
  cases instituteOrSocietyMember <;> cases faithfulWithDignityOfficeOrFunction <;> decide

/-- Sufficient local test: fixing faithfulWithDignityOfficeOrFunction = true, offence1398p1Or1395p3 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonClericOrOtherCoveredSubjectGround_sufficient (instituteOrSocietyMember : Bool) :
    nonClericOrOtherCoveredSubjectGround instituteOrSocietyMember true true = true := by
  cases instituteOrSocietyMember <;> decide

/-- Deprivation of office and other just sanctions; dismissal possible where warranted. -/
def protectedOffenceDismissalGate (offence1398p1 : Bool) (caseCallsForDismissal : Bool) : Bool :=
  (offence1398p1 && caseCallsForDismissal)

/-- Sufficient local test: fixing caseCallsForDismissal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem protectedOffenceDismissalGate_blocked (offence1398p1 : Bool) :
    protectedOffenceDismissalGate offence1398p1 false = false := by
  cases offence1398p1 <;> decide

end CanonLaw.BookVI.Canon1398
