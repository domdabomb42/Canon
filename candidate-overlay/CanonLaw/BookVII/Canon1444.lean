import Std

namespace CanonLaw.BookVII.Canon1444

/- Canon 1444: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 item 2: higher instance route. -/
def rotaHigherInstanceGate (previousAdjudication : Bool) (thirdOrFurtherInstance : Bool) (notResJudicata : Bool) : Bool :=
  (previousAdjudication && thirdOrFurtherInstance && notResJudicata)

/-- Sufficient local test: fixing notResJudicata = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rotaHigherInstanceGate_blocked (previousAdjudication : Bool) (thirdOrFurtherInstance : Bool) :
    rotaHigherInstanceGate previousAdjudication thirdOrFurtherInstance false = false := by
  cases previousAdjudication <;> cases thirdOrFurtherInstance <;> decide

/-- p1i1: Second grade route. -/
def rotaSecondInstanceJurisdiction (ordinaryFirstInstanceAdjudicated : Bool) (legitimateAppealToSee : Bool) : Bool :=
  (ordinaryFirstInstanceAdjudicated && legitimateAppealToSee)

/-- Sufficient local test: fixing legitimateAppealToSee = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rotaSecondInstanceJurisdiction_blocked (ordinaryFirstInstanceAdjudicated : Bool) :
    rotaSecondInstanceJurisdiction ordinaryFirstInstanceAdjudicated false = false := by
  cases ordinaryFirstInstanceAdjudicated <;> decide

/-- p1i2: Third and further grade route. -/
def rotaFurtherInstanceJurisdiction (alreadyAdjudicated : Bool) (furtherInstance : Bool) (resJudicata : Bool) : Bool :=
  (alreadyAdjudicated && furtherInstance && (!resJudicata))

/-- Sufficient local test: fixing resJudicata = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rotaFurtherInstanceJurisdiction_blocked (alreadyAdjudicated : Bool) (furtherInstance : Bool) :
    rotaFurtherInstanceJurisdiction alreadyAdjudicated furtherInstance true = false := by
  cases alreadyAdjudicated <;> cases furtherInstance <;> decide

/-- p2: First instance route; entrusting rescript governs later grades. -/
def rotaReservedFirstInstanceJurisdiction (reserved1405p3 : Bool) (papalEntrustment : Bool) : Bool :=
  (reserved1405p3 || papalEntrustment)

/-- Sufficient local test: fixing papalEntrustment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rotaReservedFirstInstanceJurisdiction_sufficient (reserved1405p3 : Bool) :
    rotaReservedFirstInstanceJurisdiction reserved1405p3 true = true := by
  cases reserved1405p3 <;> decide

/-- Second-instance route independently of higher-instance route. -/
def rotaSecondInstanceRoute (ordinaryFirstInstanceJudgment : Bool) (legitimateAppealToSee : Bool) : Bool :=
  (ordinaryFirstInstanceJudgment && legitimateAppealToSee)

/-- Sufficient local test: fixing legitimateAppealToSee = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rotaSecondInstanceRoute_blocked (ordinaryFirstInstanceJudgment : Bool) :
    rotaSecondInstanceRoute ordinaryFirstInstanceJudgment false = false := by
  cases ordinaryFirstInstanceJudgment <;> decide

end CanonLaw.BookVII.Canon1444
