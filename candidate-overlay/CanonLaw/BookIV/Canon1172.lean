import Std

namespace CanonLaw.BookIV.Canon1172

/- Canon 1172: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: permission required; priest qualification in §2. -/
def exorcismLiceityGate (specialExpressOrdinaryPermission : Bool) : Bool :=
  specialExpressOrdinaryPermission

/-- p2: Eligibility for permission, not actual permission. -/
def exorcistQualificationGate (presbyter : Bool) (piety : Bool) (knowledge : Bool) (prudence : Bool) (integrity : Bool) : Bool :=
  (presbyter && piety && knowledge && prudence && integrity)

/-- Sufficient local test: fixing integrity = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exorcistQualificationGate_blocked (presbyter : Bool) (piety : Bool) (knowledge : Bool) (prudence : Bool) :
    exorcistQualificationGate presbyter piety knowledge prudence false = false := by
  cases presbyter <;> cases piety <;> cases knowledge <;> cases prudence <;> decide

end CanonLaw.BookIV.Canon1172
