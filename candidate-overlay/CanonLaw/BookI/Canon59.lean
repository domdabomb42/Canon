import Std

namespace CanonLaw.BookI.Canon59

/- Canon 59: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary written rescript at request, including privilege/dispensation/other favor. -/
def rescriptClassification (administrativeAct : Bool) (competentExecutive : Bool) (written : Bool) (petition : Bool) (favor : Bool) : Bool :=
  (administrativeAct && competentExecutive && written && petition && favor)

/-- Sufficient local test: fixing favor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rescriptClassification_blocked (administrativeAct : Bool) (competentExecutive : Bool) (written : Bool) (petition : Bool) :
    rescriptClassification administrativeAct competentExecutive written petition false = false := by
  cases administrativeAct <;> cases competentExecutive <;> cases written <;> cases petition <;> decide

/-- §2: extension of rescript rules, not classification of oral favor as written. -/
def oralRulesApply (oralPermissionOrFavor : Bool) (contraryEvidence : Bool) : Bool :=
  (oralPermissionOrFavor && (!contraryEvidence))

/-- Sufficient local test: fixing contraryEvidence = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oralRulesApply_blocked (oralPermissionOrFavor : Bool) :
    oralRulesApply oralPermissionOrFavor true = false := by
  cases oralPermissionOrFavor <;> decide

end CanonLaw.BookI.Canon59
