import Std

namespace CanonLaw.BookII.Canon211

/- Canon 211: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Right and duty to advance proclamation of salvation. -/
def missionRightAndDuty (faithful : Bool) : Bool :=
  faithful

/-- [main] Right distinguished from obligation. -/
def missionRight (faithful : Bool) : Bool :=
  faithful

/-- [main] Independent obligation to further the mission. -/
def missionDuty (faithful : Bool) : Bool :=
  faithful

end CanonLaw.BookII.Canon211
