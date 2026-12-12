import Std

namespace CanonLaw.BookVII.Canon1578

/- Canon 1578: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: disclose methods, identification and reasoning. -/
def expertMethodDisclosureDuty (expertReport : Bool) : Bool :=
  expertReport

/-- p1: Separate reports unless judge orders signed joint report. -/
def separateExpertReportDuty (multipleExperts : Bool) (jointReportDecree : Bool) : Bool :=
  (multipleExperts && (!jointReportDecree))

/-- Sufficient local test: fixing jointReportDecree = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem separateExpertReportDuty_blocked (multipleExperts : Bool) :
    separateExpertReportDuty multipleExperts true = false := by
  cases multipleExperts <;> decide

/-- p3: Judge may summon expert. -/
def expertClarificationSummonsGate (laterExplanationNecessary : Bool) : Bool :=
  laterExplanationNecessary

/-- All three report contents needed. -/
def expertIdentityMethodBasisReportGate (identityEvidence : Bool) (method : Bool) (argumentsForConclusion : Bool) : Bool :=
  (identityEvidence && method && argumentsForConclusion)

/-- Sufficient local test: fixing argumentsForConclusion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem expertIdentityMethodBasisReportGate_blocked (identityEvidence : Bool) (method : Bool) :
    expertIdentityMethodBasisReportGate identityEvidence method false = false := by
  cases identityEvidence <;> cases method <;> decide

end CanonLaw.BookVII.Canon1578
