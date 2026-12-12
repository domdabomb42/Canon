import Std

namespace CanonLaw.BookII.Canon651

/- Canon 651: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: qualifications. -/
def directorGate (instituteMember : Bool) (perpetualVows : Bool) (legitimatelyDesignated : Bool) : Bool :=
  (instituteMember && perpetualVows && legitimatelyDesignated)

/-- Sufficient local test: fixing legitimatelyDesignated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem directorGate_blocked (instituteMember : Bool) (perpetualVows : Bool) :
    directorGate instituteMember perpetualVows false = false := by
  cases instituteMember <;> cases perpetualVows <;> decide

/-- [p2] Assistants under director's authority. -/
def noviceDirectorAssistantGate (needAssistant : Bool) (subjectToDirector : Bool) : Bool :=
  (needAssistant && subjectToDirector)

/-- Sufficient local test: fixing subjectToDirector = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem noviceDirectorAssistantGate_blocked (needAssistant : Bool) :
    noviceDirectorAssistantGate needAssistant false = false := by
  cases needAssistant <;> decide

/-- [p3] Adequate preparation and freedom from impeding duties. -/
def noviceFormatorPreparationGate (formator : Bool) (prepared : Bool) (freeOfImpedingDuties : Bool) : Bool :=
  (formator && prepared && freeOfImpedingDuties)

/-- Sufficient local test: fixing freeOfImpedingDuties = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem noviceFormatorPreparationGate_blocked (formator : Bool) (prepared : Bool) :
    noviceFormatorPreparationGate formator prepared false = false := by
  cases formator <;> cases prepared <;> decide

end CanonLaw.BookII.Canon651
