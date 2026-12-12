import Std

namespace CanonLaw.BookII.Canon573

/- Canon 573: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann573-606_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: institutional route, not exhaustive consecrated-life status. -/
def consecratedInstituteRoute (freelyAssumed : Bool) (canonicallyErected : Bool) (sacredBonds : Bool) (properLaw : Bool) : Bool :=
  (freelyAssumed && canonicallyErected && sacredBonds && properLaw)

/-- Sufficient local test: fixing properLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem consecratedInstituteRoute_blocked (freelyAssumed : Bool) (canonicallyErected : Bool) (sacredBonds : Bool) :
    consecratedInstituteRoute freelyAssumed canonicallyErected sacredBonds false = false := by
  cases freelyAssumed <;> cases canonicallyErected <;> cases sacredBonds <;> decide

/-- [p1] Descriptive classification of stable consecrated life; theological ends not decision predicates. -/
def stableConsecratedLifeClassification (stableLife : Bool) (professionCounsels : Bool) (specialDedication : Bool) : Bool :=
  (stableLife && professionCounsels && specialDedication)

/-- Sufficient local test: fixing specialDedication = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem stableConsecratedLifeClassification_blocked (stableLife : Bool) (professionCounsels : Bool) :
    stableConsecratedLifeClassification stableLife professionCounsels false = false := by
  cases stableLife <;> cases professionCounsels <;> decide

end CanonLaw.BookII.Canon573
