import Std

namespace CanonLaw.BookV.Canon1263

/- Canon 1263: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Ordinary tax competence conditions. -/
def ordinaryDiocesanTaxGate (publicJuridicPersonSubject : Bool) (moderateTax : Bool) (proportionalIncome : Bool) (councilsHeard : Bool) : Bool :=
  (publicJuridicPersonSubject && moderateTax && proportionalIncome && councilsHeard)

/-- Sufficient local test: fixing councilsHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryDiocesanTaxGate_blocked (publicJuridicPersonSubject : Bool) (moderateTax : Bool) (proportionalIncome : Bool) :
    ordinaryDiocesanTaxGate publicJuridicPersonSubject moderateTax proportionalIncome false = false := by
  cases publicJuridicPersonSubject <;> cases moderateTax <;> cases proportionalIncome <;> decide

/-- Extraordinary exaction route; more extensive rights from particular law/custom separate. -/
def extraordinaryTaxGate (otherNaturalOrJuridicPerson : Bool) (graveNecessity : Bool) (moderateTax : Bool) (proportionalIncome : Bool) (councilsHeard : Bool) : Bool :=
  (otherNaturalOrJuridicPerson && graveNecessity && moderateTax && proportionalIncome && councilsHeard)

/-- Sufficient local test: fixing councilsHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extraordinaryTaxGate_blocked (otherNaturalOrJuridicPerson : Bool) (graveNecessity : Bool) (moderateTax : Bool) (proportionalIncome : Bool) :
    extraordinaryTaxGate otherNaturalOrJuridicPerson graveNecessity moderateTax proportionalIncome false = false := by
  cases otherNaturalOrJuridicPerson <;> cases graveNecessity <;> cases moderateTax <;> cases proportionalIncome <;> decide

end CanonLaw.BookV.Canon1263
