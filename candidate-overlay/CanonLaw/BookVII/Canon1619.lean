import Std

namespace CanonLaw.BookVII.Canon1619

/- Canon 1619: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Sentence cures specified procedural nullity. -/
def positiveLawNullityCure (privateGoodCase : Bool) (positiveLawActNullity : Bool) (knownNotRaisedBeforeSentence : Bool) (not1622Or1623Exception : Bool) : Bool :=
  (privateGoodCase && positiveLawActNullity && knownNotRaisedBeforeSentence && not1622Or1623Exception)

/-- Sufficient local test: fixing not1622Or1623Exception = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem positiveLawNullityCure_blocked (privateGoodCase : Bool) (positiveLawActNullity : Bool) (knownNotRaisedBeforeSentence : Bool) :
    positiveLawNullityCure privateGoodCase positiveLawActNullity knownNotRaisedBeforeSentence false = false := by
  cases privateGoodCase <;> cases positiveLawActNullity <;> cases knownNotRaisedBeforeSentence <;> decide

end CanonLaw.BookVII.Canon1619
