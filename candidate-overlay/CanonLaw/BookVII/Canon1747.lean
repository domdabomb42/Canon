import Std

namespace CanonLaw.BookVII.Canon1747

/- Canon 1747: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: administrator rather than new pastor during recourse. -/
def replacementPastorBar (removalRecoursePending : Bool) : Bool :=
  removalRecoursePending

/-- §1: abstain from office, vacate house, deliver parish property subject to §2 house exception. -/
def removedPastorHandoverDuty (removedPastor : Bool) : Bool :=
  removedPastor

/-- §2: retain use of residence while need lasts, even exclusively. -/
def infirmPastorResidenceProtection (removedPastor : Bool) (ill : Bool) (cannotMoveWithoutInconvenience : Bool) (necessityContinues : Bool) : Bool :=
  (removedPastor && ill && cannotMoveWithoutInconvenience && necessityContinues)

/-- Sufficient local test: fixing necessityContinues = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem infirmPastorResidenceProtection_blocked (removedPastor : Bool) (ill : Bool) (cannotMoveWithoutInconvenience : Bool) :
    infirmPastorResidenceProtection removedPastor ill cannotMoveWithoutInconvenience false = false := by
  cases removedPastor <;> cases ill <;> cases cannotMoveWithoutInconvenience <;> decide

/-- §3: administrator rather than permanent new pastor. -/
def administratorDuringRecourseDuty (removalRecoursePending : Bool) : Bool :=
  removalRecoursePending

end CanonLaw.BookVII.Canon1747
