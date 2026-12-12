import Std

namespace CanonLaw.BookIV.Canon1183

/- Canon 1183: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: treated as faithful for funerals. -/
def catechumenFuneralAssimilation (catechumen : Bool) : Bool :=
  catechumen

/-- p2: Permission power, not automatic grant. -/
def intendedBaptismChildFuneralPermission (localOrdinary : Bool) (parentsIntendedBaptism : Bool) (diedBeforeBaptism : Bool) : Bool :=
  (localOrdinary && parentsIntendedBaptism && diedBeforeBaptism)

/-- Sufficient local test: fixing diedBeforeBaptism = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem intendedBaptismChildFuneralPermission_blocked (localOrdinary : Bool) (parentsIntendedBaptism : Bool) :
    intendedBaptismChildFuneralPermission localOrdinary parentsIntendedBaptism false = false := by
  cases localOrdinary <;> cases parentsIntendedBaptism <;> decide

/-- p3: Exceptional funeral permission. -/
def nonCatholicFuneralPermission (localOrdinaryPrudentJudgment : Bool) (baptizedNonCatholic : Bool) (noContraryIntentionEvident : Bool) (ownMinisterUnavailable : Bool) : Bool :=
  (localOrdinaryPrudentJudgment && baptizedNonCatholic && noContraryIntentionEvident && ownMinisterUnavailable)

/-- Sufficient local test: fixing ownMinisterUnavailable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonCatholicFuneralPermission_blocked (localOrdinaryPrudentJudgment : Bool) (baptizedNonCatholic : Bool) (noContraryIntentionEvident : Bool) :
    nonCatholicFuneralPermission localOrdinaryPrudentJudgment baptizedNonCatholic noContraryIntentionEvident false = false := by
  cases localOrdinaryPrudentJudgment <;> cases baptizedNonCatholic <;> cases noContraryIntentionEvident <;> decide

end CanonLaw.BookIV.Canon1183
