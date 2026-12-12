import Std

namespace CanonLaw.BookII.Canon279

/- Canon 279: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: continued sacred studies obligation after ordination; other instruction requirements separate. -/
def continuingStudiesDuty (cleric : Bool) : Bool :=
  cleric

/-- [p2] Post-ordination sessions under particular law. -/
def pastoralContinuingEducationDuty (priest : Bool) (particularLawSessionDue : Bool) : Bool :=
  (priest && particularLawSessionDue)

/-- Sufficient local test: fixing particularLawSessionDue = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastoralContinuingEducationDuty_blocked (priest : Bool) :
    pastoralContinuingEducationDuty priest false = false := by
  cases priest <;> decide

/-- [p3] Acquire relevant ancillary knowledge. -/
def ancillaryStudyDuty (cleric : Bool) (scienceContributesToMinistry : Bool) : Bool :=
  (cleric && scienceContributesToMinistry)

/-- Sufficient local test: fixing scienceContributesToMinistry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ancillaryStudyDuty_blocked (cleric : Bool) :
    ancillaryStudyDuty cleric false = false := by
  cases cleric <;> decide

end CanonLaw.BookII.Canon279
