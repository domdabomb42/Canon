import Std

namespace CanonLaw.BookII.Canon242

/- Canon 242: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: duty to observe national program; amendment-sensitive §1 not modeled. -/
def formationProgramDuty (seminary : Bool) : Bool :=
  seminary

/-- [p1] 2022 version; adaptation also needs confirmation. -/
def formationProgramConfirmationGate (conferenceEstablished : Bool) (supremeNormsObserved : Bool) (holySeeConfirmation : Bool) : Bool :=
  (conferenceEstablished && supremeNormsObserved && holySeeConfirmation)

/-- Sufficient local test: fixing holySeeConfirmation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem formationProgramConfirmationGate_blocked (conferenceEstablished : Bool) (supremeNormsObserved : Bool) :
    formationProgramConfirmationGate conferenceEstablished supremeNormsObserved false = false := by
  cases conferenceEstablished <;> cases supremeNormsObserved <;> decide

/-- [p1] Confirmation of changed program. -/
def formationProgramAdaptationGate (newCircumstances : Bool) (holySeeConfirmation : Bool) : Bool :=
  (newCircumstances && holySeeConfirmation)

/-- Sufficient local test: fixing holySeeConfirmation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem formationProgramAdaptationGate_blocked (newCircumstances : Bool) :
    formationProgramAdaptationGate newCircumstances false = false := by
  cases newCircumstances <;> decide

/-- [p2] All seminaries in relevant scope observe program. -/
def seminaryProgramComplianceDuty (diocesanOrInterdiocesanSeminary : Bool) : Bool :=
  diocesanOrInterdiocesanSeminary

end CanonLaw.BookII.Canon242
