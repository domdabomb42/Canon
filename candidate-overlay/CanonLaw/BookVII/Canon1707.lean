import Std

namespace CanonLaw.BookVII.Canon1707

/- Canon 1707: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: absence alone insufficient for declaration. -/
def presumedDeathDeclarationGate (bishop : Bool) (competentInvestigation : Bool) (moralCertainty : Bool) (absenceAlone : Bool) : Bool :=
  (bishop && competentInvestigation && moralCertainty && (!absenceAlone))

/-- Sufficient local test: fixing absenceAlone = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presumedDeathDeclarationGate_blocked (bishop : Bool) (competentInvestigation : Bool) (moralCertainty : Bool) :
    presumedDeathDeclarationGate bishop competentInvestigation moralCertainty true = false := by
  cases bishop <;> cases competentInvestigation <;> cases moralCertainty <;> decide

/-- p1: No recognition of freedom from bond without document or declaration; not proof of actual survival. -/
def noDocumentNoFreedomPresumption (authenticDeathDocument : Bool) (bishopPresumedDeathDeclaration : Bool) : Bool :=
  ((!authenticDeathDocument) && (!bishopPresumedDeathDeclaration))

/-- Sufficient local test: fixing bishopPresumedDeathDeclaration = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem noDocumentNoFreedomPresumption_blocked (authenticDeathDocument : Bool) :
    noDocumentNoFreedomPresumption authenticDeathDocument true = false := by
  cases authenticDeathDocument <;> decide

/-- p3: Consult Apostolic See in doubtful and complicated cases; conjunction reflects Latin dubiis et implexis. -/
def presumedDeathConsultationDuty (uncertainCase : Bool) (complicatedCase : Bool) : Bool :=
  (uncertainCase && complicatedCase)

/-- Sufficient local test: fixing complicatedCase = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem presumedDeathConsultationDuty_blocked (uncertainCase : Bool) :
    presumedDeathConsultationDuty uncertainCase false = false := by
  cases uncertainCase <;> decide

end CanonLaw.BookVII.Canon1707
