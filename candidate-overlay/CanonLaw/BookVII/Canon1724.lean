import Std

namespace CanonLaw.BookVII.Canon1724

/- Canon 1724: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1717-1731_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: consent gate for withdrawal by promoter. -/
def renunciationValidityGate (ordinaryCommandOrConsent : Bool) (accusedAcceptance : Bool) (accusedDeclaredAbsent : Bool) : Bool :=
  (ordinaryCommandOrConsent && (accusedAcceptance || accusedDeclaredAbsent))

/-- Sufficient local test: fixing ordinaryCommandOrConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem renunciationValidityGate_blocked (accusedAcceptance : Bool) (accusedDeclaredAbsent : Bool) :
    renunciationValidityGate false accusedAcceptance accusedDeclaredAbsent = false := by
  cases accusedAcceptance <;> cases accusedDeclaredAbsent <;> decide

/-- Sufficient local test: fixing ordinaryCommandOrConsent = true, accusedDeclaredAbsent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem renunciationValidityGate_sufficient (accusedAcceptance : Bool) :
    renunciationValidityGate true accusedAcceptance true = true := by
  cases accusedAcceptance <;> decide

/-- p1: Authorization route distinct from validity by acceptance. -/
def promoterRenunciationAuthority (promoter : Bool) (ordinaryCommandOrConsent : Bool) : Bool :=
  (promoter && ordinaryCommandOrConsent)

/-- Sufficient local test: fixing ordinaryCommandOrConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem promoterRenunciationAuthority_blocked (promoter : Bool) :
    promoterRenunciationAuthority promoter false = false := by
  cases promoter <;> decide

end CanonLaw.BookVII.Canon1724
