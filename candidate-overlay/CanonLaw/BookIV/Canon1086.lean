import Std

namespace CanonLaw.BookIV.Canon1086

/- Canon 1086: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: disparity of cult impediment, amended 2009. -/
def disparityInvalidity (catholicParty : Bool) (otherUnbaptized : Bool) (noValidDispensation : Bool) : Bool :=
  (catholicParty && otherUnbaptized && noValidDispensation)

/-- Sufficient local test: fixing noValidDispensation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem disparityInvalidity_blocked (catholicParty : Bool) (otherUnbaptized : Bool) :
    disparityInvalidity catholicParty otherUnbaptized false = false := by
  cases catholicParty <;> cases otherUnbaptized <;> decide

/-- p2: Necessary conditions for dispensation, not actual grant. -/
def disparityDispensationConditions (disparityImpediment : Bool) (mixedConditions1125and1126 : Bool) : Bool :=
  (disparityImpediment && mixedConditions1125and1126)

/-- Sufficient local test: fixing mixedConditions1125and1126 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem disparityDispensationConditions_blocked (disparityImpediment : Bool) :
    disparityDispensationConditions disparityImpediment false = false := by
  cases disparityImpediment <;> decide

/-- p3: Favor of marriage until certainty. -/
def doubtfulBaptismMarriagePresumption (baptismCommonlyHeldOrDoubtful : Bool) (certainDisparityProof : Bool) : Bool :=
  (baptismCommonlyHeldOrDoubtful && (!certainDisparityProof))

/-- Sufficient local test: fixing certainDisparityProof = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem doubtfulBaptismMarriagePresumption_blocked (baptismCommonlyHeldOrDoubtful : Bool) :
    doubtfulBaptismMarriagePresumption baptismCommonlyHeldOrDoubtful true = false := by
  cases baptismCommonlyHeldOrDoubtful <;> decide

end CanonLaw.BookIV.Canon1086
