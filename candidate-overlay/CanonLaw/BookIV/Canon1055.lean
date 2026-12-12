import Std

namespace CanonLaw.BookIV.Canon1055

/- Canon 1055: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: valid marriage of baptized necessarily sacramental. -/
def sacramentalMarriageConsequence (validMarriage : Bool) (bothBaptized : Bool) : Bool :=
  (validMarriage && bothBaptized)

/-- Sufficient local test: fixing bothBaptized = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sacramentalMarriageConsequence_blocked (validMarriage : Bool) :
    sacramentalMarriageConsequence validMarriage false = false := by
  cases validMarriage <;> decide

/-- p1: Descriptive account of covenant and its ends; nature is not measured by actual fertility; not sufficient for validity. -/
def matrimonialCovenantClassification (manAndWoman : Bool) (wholeLifePartnership : Bool) (orderedSpousalGood : Bool) (orderedProcreationEducation : Bool) : Bool :=
  (manAndWoman && wholeLifePartnership && orderedSpousalGood && orderedProcreationEducation)

/-- Sufficient local test: fixing orderedProcreationEducation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem matrimonialCovenantClassification_blocked (manAndWoman : Bool) (wholeLifePartnership : Bool) (orderedSpousalGood : Bool) :
    matrimonialCovenantClassification manAndWoman wholeLifePartnership orderedSpousalGood false = false := by
  cases manAndWoman <;> cases wholeLifePartnership <;> cases orderedSpousalGood <;> decide

/-- p1: Sacramental status of valid marriage of baptized persons, read with §2. -/
def sacramentalDignityConsequence (validMarriage : Bool) (bothBaptized : Bool) : Bool :=
  (validMarriage && bothBaptized)

/-- Sufficient local test: fixing bothBaptized = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sacramentalDignityConsequence_blocked (validMarriage : Bool) :
    sacramentalDignityConsequence validMarriage false = false := by
  cases validMarriage <;> decide

end CanonLaw.BookIV.Canon1055
