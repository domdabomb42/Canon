import Std

namespace CanonLaw.BookVI.Canon1338

/- Canon 1338: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: cannot deprive, exercise may be prohibited. -/
def deprivationBar (powerOfOrder : Bool) (academicDegree : Bool) : Bool :=
  (powerOfOrder || academicDegree)

/-- Sufficient local test: fixing academicDegree = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deprivationBar_sufficient (powerOfOrder : Bool) :
    deprivationBar powerOfOrder true = true := by
  cases powerOfOrder <;> decide

/-- No effect on objects beyond establishing superior's power. -/
def expiatoryOutsideControlBar (listedExpiatoryPenalty : Bool) (objectOutsideSuperiorControl : Bool) : Bool :=
  (listedExpiatoryPenalty && objectOutsideSuperiorControl)

/-- Sufficient local test: fixing objectOutsideSuperiorControl = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expiatoryOutsideControlBar_blocked (listedExpiatoryPenalty : Bool) :
    expiatoryOutsideControlBar listedExpiatoryPenalty false = false := by
  cases listedExpiatoryPenalty <;> decide

/-- Extends death/request exception where applicable. -/
def prohibitionExceptionExtension (prohibitionUnder1336p3 : Bool) (exceptionUnder1335p2 : Bool) : Bool :=
  (prohibitionUnder1336p3 && exceptionUnder1335p2)

/-- Sufficient local test: fixing exceptionUnder1335p2 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem prohibitionExceptionExtension_blocked (prohibitionUnder1336p3 : Bool) :
    prohibitionExceptionExtension prohibitionUnder1336p3 false = false := by
  cases prohibitionUnder1336p3 <;> decide

/-- Permitted statutory category; express establishment and c.1318 separate. -/
def automaticExpiatoryCategoryGate (prohibitionUnder1336p3 : Bool) (otherLawOrPreceptEstablished : Bool) : Bool :=
  (prohibitionUnder1336p3 || otherLawOrPreceptEstablished)

/-- Sufficient local test: fixing otherLawOrPreceptEstablished = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem automaticExpiatoryCategoryGate_sufficient (prohibitionUnder1336p3 : Bool) :
    automaticExpiatoryCategoryGate prohibitionUnder1336p3 true = true := by
  cases prohibitionUnder1336p3 <;> decide

/-- This prohibition itself is never nullifying; other invalidity grounds remain possible. -/
def prohibitionDoesNotNullifyBy1338 (prohibitionUnder1336p3 : Bool) : Bool :=
  prohibitionUnder1336p3

end CanonLaw.BookVI.Canon1338
