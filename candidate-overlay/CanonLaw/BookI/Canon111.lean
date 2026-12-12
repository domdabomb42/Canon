import Std

namespace CanonLaw.BookI.Canon111

/- Canon 111: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 2016 §3: candidate at fourteen may choose sui iuris Church; choice and enrollment remain separate facts. -/
def choiceAtFourteen (completedYears : Nat) (baptismCandidate : Bool) : Bool :=
  ((decide (completedYears ≥ 14)) && baptismCandidate)

/-- 2016 §2: enrollment in Church of sole Catholic parent; no particular Church identity inferred. -/
def singleCatholicParent (oneCatholicParent : Bool) (baptized : Bool) : Bool :=
  (oneCatholicParent && baptized)

/-- Sufficient local test: fixing baptized = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem singleCatholicParent_blocked (oneCatholicParent : Bool) :
    singleCatholicParent oneCatholicParent false = false := by
  cases oneCatholicParent <;> decide

/-- 2016 §1: two Latin parents or mixed Catholic Churches with agreement; §2 sole Catholic parent separate; actual parental Churches supplied. -/
def latinEnrollmentParents (baptized : Bool) (bothLatin : Bool) (oneLatin : Bool) (otherCatholic : Bool) (mutualLatinChoice : Bool) : Bool :=
  (baptized && (bothLatin || (oneLatin && otherCatholic && mutualLatinChoice)))

/-- Sufficient local test: fixing baptized = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem latinEnrollmentParents_blocked (bothLatin : Bool) (oneLatin : Bool) (otherCatholic : Bool) (mutualLatinChoice : Bool) :
    latinEnrollmentParents false bothLatin oneLatin otherCatholic mutualLatinChoice = false := by
  cases bothLatin <;> cases oneLatin <;> cases otherCatholic <;> cases mutualLatinChoice <;> decide

/-- Sufficient local test: fixing baptized = true, bothLatin = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem latinEnrollmentParents_sufficient (oneLatin : Bool) (otherCatholic : Bool) (mutualLatinChoice : Bool) :
    latinEnrollmentParents true true oneLatin otherCatholic mutualLatinChoice = true := by
  cases oneLatin <;> cases otherCatholic <;> cases mutualLatinChoice <;> decide

/-- 2016 §1: absent concordant choice, father's sui iuris Church; scope where one Latin parent, §2 sole Catholic parent separate. -/
def fatherChurchDefault (baptized : Bool) (bothCatholic : Bool) (differentChurches : Bool) (oneLatin : Bool) (noAgreement : Bool) : Bool :=
  (baptized && bothCatholic && differentChurches && oneLatin && noAgreement)

/-- Sufficient local test: fixing noAgreement = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem fatherChurchDefault_blocked (baptized : Bool) (bothCatholic : Bool) (differentChurches : Bool) (oneLatin : Bool) :
    fatherChurchDefault baptized bothCatholic differentChurches oneLatin false = false := by
  cases baptized <;> cases bothCatholic <;> cases differentChurches <;> cases oneLatin <;> decide

/-- 2016 §3: a qualifying baptismal choice determines enrollment; does not itself effect a later transfer. -/
def churchChoiceEnrollment (baptized : Bool) (completedYears : Nat) (lawfulChoice : Bool) : Bool :=
  (baptized && (decide (completedYears ≥ 14)) && lawfulChoice)

end CanonLaw.BookI.Canon111
