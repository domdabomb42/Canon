import Std

namespace CanonLaw.BookVII.Canon1457

/- Canon 1457: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: one statutory disciplinary ground. -/
def refusalPenaltyGround (judge : Bool) (certainlyManifestlyCompetent : Bool) (refusesJudgment : Bool) : Bool :=
  (judge && certainlyManifestlyCompetent && refusesJudgment)

/-- Sufficient local test: fixing refusesJudgment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem refusalPenaltyGround_blocked (judge : Bool) (certainlyManifestlyCompetent : Bool) :
    refusalPenaltyGround judge certainlyManifestlyCompetent false = false := by
  cases judge <;> cases certainlyManifestlyCompetent <;> decide

/-- p2: Personnel sanction route. -/
def tribunalPersonnelSanctionGate (tribunalMinisterOrPersonnel : Bool) (qualifyingFailure : Bool) : Bool :=
  (tribunalMinisterOrPersonnel && qualifyingFailure)

/-- Sufficient local test: fixing qualifyingFailure = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem tribunalPersonnelSanctionGate_blocked (tribunalMinisterOrPersonnel : Bool) :
    tribunalPersonnelSanctionGate tribunalMinisterOrPersonnel false = false := by
  cases tribunalMinisterOrPersonnel <;> decide

/-- Competent authority may penalize including deprivation of office. -/
def additionalJudicialSanctionGround (unsupportedCompetenceAndDecision : Bool) (secrecyBreach : Bool) (harmToLitigants : Bool) (malice : Bool) (grossNegligence : Bool) : Bool :=
  (unsupportedCompetenceAndDecision || secrecyBreach || (harmToLitigants && (malice || grossNegligence)))

/-- Sufficient local test: fixing unsupportedCompetenceAndDecision = false, secrecyBreach = false, harmToLitigants = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalJudicialSanctionGround_blocked (malice : Bool) (grossNegligence : Bool) :
    additionalJudicialSanctionGround false false false malice grossNegligence = false := by
  cases malice <;> cases grossNegligence <;> decide

/-- Sufficient local test: fixing secrecyBreach = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalJudicialSanctionGround_sufficient (unsupportedCompetenceAndDecision : Bool) (harmToLitigants : Bool) (malice : Bool) (grossNegligence : Bool) :
    additionalJudicialSanctionGround unsupportedCompetenceAndDecision true harmToLitigants malice grossNegligence = true := by
  cases unsupportedCompetenceAndDecision <;> cases harmToLitigants <;> cases malice <;> cases grossNegligence <;> decide

end CanonLaw.BookVII.Canon1457
