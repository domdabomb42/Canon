import Std

namespace CanonLaw.BookVII.Canon1540

/- Canon 1540: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: classification. -/
def publicEcclesialDocumentClass (publicPerson : Bool) (exercisingChurchFunction : Bool) (solemnitiesObserved : Bool) : Bool :=
  (publicPerson && exercisingChurchFunction && solemnitiesObserved)

/-- Sufficient local test: fixing solemnitiesObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicEcclesialDocumentClass_blocked (publicPerson : Bool) (exercisingChurchFunction : Bool) :
    publicEcclesialDocumentClass publicPerson exercisingChurchFunction false = false := by
  cases publicPerson <;> cases exercisingChurchFunction <;> decide

/-- p2: Civil public document classification. -/
def publicCivilDocumentClass (recognizedByLocalCivilLaw : Bool) : Bool :=
  recognizedByLocalCivilLaw

/-- p3: Residual classification for document. -/
def privateDocumentClass (publicEcclesiastical : Bool) (publicCivil : Bool) : Bool :=
  (!(publicEcclesiastical || publicCivil))

/-- Sufficient local test: fixing publicCivil = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateDocumentClass_blocked (publicEcclesiastical : Bool) :
    privateDocumentClass publicEcclesiastical true = false := by
  cases publicEcclesiastical <;> decide

end CanonLaw.BookVII.Canon1540
