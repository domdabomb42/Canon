import Std

namespace CanonLaw.BookII.Canon345

/- Canon 345: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Subject classification for special assembly. -/
def specialSessionSubject (synodSession : Bool) (concernsDeterminateRegion : Bool) : Bool :=
  (synodSession && concernsDeterminateRegion)

/-- Sufficient local test: fixing concernsDeterminateRegion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specialSessionSubject_blocked (synodSession : Bool) :
    specialSessionSubject synodSession false = false := by
  cases synodSession <;> decide

/-- General session may be ordinary or extraordinary; distinction from regional special session. -/
def generalSessionClassification (synodSession : Bool) (concernsUniversalChurch : Bool) : Bool :=
  (synodSession && concernsUniversalChurch)

/-- Sufficient local test: fixing concernsUniversalChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem generalSessionClassification_blocked (synodSession : Bool) :
    generalSessionClassification synodSession false = false := by
  cases synodSession <;> decide

end CanonLaw.BookII.Canon345
