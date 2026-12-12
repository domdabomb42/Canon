import Std

namespace CanonLaw.BookIV.Canon1108

/- Canon 1108: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary form, subject to exceptions and 2016 §3 priest-only rule in Eastern cases. -/
def ordinaryFormGate (competentAssistant : Bool) (witnesses : Nat) : Bool :=
  (competentAssistant && (decide (witnesses ≥ 2)))

/-- p3: 2016 amendment; addresses assisted marriage, not witness-only route. -/
def easternMarriageAssistantInvalidity (bothEasternOrLatinEastern : Bool) (assistantNotPriest : Bool) : Bool :=
  (bothEasternOrLatinEastern && assistantNotPriest)

/-- Sufficient local test: fixing assistantNotPriest = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem easternMarriageAssistantInvalidity_blocked (bothEasternOrLatinEastern : Bool) :
    easternMarriageAssistantInvalidity bothEasternOrLatinEastern false = false := by
  cases bothEasternOrLatinEastern <;> decide

/-- p2: Functional definition of assistance. -/
def canonicalAssistantDefinitionGate (present : Bool) (asksManifestation : Bool) (receivesInChurchName : Bool) : Bool :=
  (present && asksManifestation && receivesInChurchName)

/-- Sufficient local test: fixing receivesInChurchName = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem canonicalAssistantDefinitionGate_blocked (present : Bool) (asksManifestation : Bool) :
    canonicalAssistantDefinitionGate present asksManifestation false = false := by
  cases present <;> cases asksManifestation <;> decide

end CanonLaw.BookIV.Canon1108
