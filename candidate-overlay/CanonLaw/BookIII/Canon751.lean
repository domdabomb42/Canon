import Std

namespace CanonLaw.BookIII.Canon751

/- Canon 751: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann747-755_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Definition only; penal imputability not implied. -/
def heresyClassification (baptized : Bool) (obstinateDenialOrDoubt : Bool) (divinelyCatholicBeliefRequired : Bool) : Bool :=
  (baptized && obstinateDenialOrDoubt && divinelyCatholicBeliefRequired)

/-- Sufficient local test: fixing divinelyCatholicBeliefRequired = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem heresyClassification_blocked (baptized : Bool) (obstinateDenialOrDoubt : Bool) :
    heresyClassification baptized obstinateDenialOrDoubt false = false := by
  cases baptized <;> cases obstinateDenialOrDoubt <;> decide

/-- Distinct classification, not adjudication of canonical offence. -/
def apostasyClassification (totalRepudiationChristianFaith : Bool) : Bool :=
  totalRepudiationChristianFaith

/-- Distinct alternative grounds; not automatically penal liability. -/
def schismClassification (refusesPapalSubmission : Bool) (refusesCommunionWithSubjectMembers : Bool) : Bool :=
  (refusesPapalSubmission || refusesCommunionWithSubjectMembers)

/-- Sufficient local test: fixing refusesCommunionWithSubjectMembers = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem schismClassification_sufficient (refusesPapalSubmission : Bool) :
    schismClassification refusesPapalSubmission true = true := by
  cases refusesPapalSubmission <;> decide

end CanonLaw.BookIII.Canon751
