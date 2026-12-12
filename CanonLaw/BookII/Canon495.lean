import Std

namespace CanonLaw.BookII.Canon495

/- Canon 495: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: establishment obligation. -/
def presbyteralCouncilDuty (dioceseExists : Bool) : Bool :=
  dioceseExists

/-- [p2] At least three priests; consult on serious matters even by letter. -/
def missionCouncilGate (apostolicVicarOrPrefect : Bool) (missionaryPriests : Nat) : Bool :=
  (apostolicVicarOrPrefect && (decide (missionaryPriests ≥ 3)))

end CanonLaw.BookII.Canon495
