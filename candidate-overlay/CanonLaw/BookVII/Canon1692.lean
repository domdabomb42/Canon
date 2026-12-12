import Std

namespace CanonLaw.BookVII.Canon1692

/- Canon 1692: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: civil forum permission route. -/
def civilSeparationPermissionGate (bishopOfResidence : Bool) (circumstancesWeighed : Bool) (noCivilEffects : Bool) (civilSentenceNotAgainstDivineLaw : Bool) : Bool :=
  (bishopOfResidence && circumstancesWeighed && (noCivilEffects || civilSentenceNotAgainstDivineLaw))

/-- Sufficient local test: fixing circumstancesWeighed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilSeparationPermissionGate_blocked (bishopOfResidence : Bool) (noCivilEffects : Bool) (civilSentenceNotAgainstDivineLaw : Bool) :
    civilSeparationPermissionGate bishopOfResidence false noCivilEffects civilSentenceNotAgainstDivineLaw = false := by
  cases bishopOfResidence <;> cases noCivilEffects <;> cases civilSentenceNotAgainstDivineLaw <;> decide

/-- Sufficient local test: fixing bishopOfResidence = true, circumstancesWeighed = true, civilSentenceNotAgainstDivineLaw = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilSeparationPermissionGate_sufficient (noCivilEffects : Bool) :
    civilSeparationPermissionGate true true noCivilEffects true = true := by
  cases noCivilEffects <;> decide

/-- p1: Default route. -/
def separationDecisionOrdinaryRoute (baptizedSpouses : Bool) (bishopDecreeOrJudicialSentence : Bool) (lawfulParticularAlternative : Bool) : Bool :=
  (baptizedSpouses && bishopDecreeOrJudicialSentence && (!lawfulParticularAlternative))

/-- Sufficient local test: fixing lawfulParticularAlternative = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem separationDecisionOrdinaryRoute_blocked (baptizedSpouses : Bool) (bishopDecreeOrJudicialSentence : Bool) :
    separationDecisionOrdinaryRoute baptizedSpouses bishopDecreeOrJudicialSentence true = false := by
  cases baptizedSpouses <;> cases bishopDecreeOrJudicialSentence <;> decide

/-- p3: Attempt referral from outset. -/
def civilEffectsDeferDuty (onlyCivilEffects : Bool) (paragraph2Observed : Bool) : Bool :=
  (onlyCivilEffects && paragraph2Observed)

/-- Sufficient local test: fixing paragraph2Observed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilEffectsDeferDuty_blocked (onlyCivilEffects : Bool) :
    civilEffectsDeferDuty onlyCivilEffects false = false := by
  cases onlyCivilEffects <;> decide

end CanonLaw.BookVII.Canon1692
