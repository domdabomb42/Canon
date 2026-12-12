import Std

namespace CanonLaw.BookVI.Canon1312

/- Canon 1312: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: two penalty classes; remedies/penances distinct. -/
def penalSanctionClass (censure : Bool) (expiatoryPenalty : Bool) : Bool :=
  (censure || expiatoryPenalty)

/-- Sufficient local test: fixing expiatoryPenalty = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penalSanctionClass_sufficient (censure : Bool) :
    penalSanctionClass censure true = true := by
  cases censure <;> decide

/-- Censure category distinct from expiatory penalties and remedies. -/
def medicinalPenaltyClassification (censure : Bool) : Bool :=
  censure

/-- Expiatory sanctions refer to c.1336. -/
def expiatoryPenaltyClassification (expiatoryPenalty : Bool) : Bool :=
  expiatoryPenalty

/-- Other expiatory penalties may be legislated subject to statutory character. -/
def additionalExpiatoryLegislationGate (competentLegislator : Bool) (deprivesSpiritualOrTemporalGood : Bool) (consistentSupernaturalPurpose : Bool) : Bool :=
  (competentLegislator && deprivesSpiritualOrTemporalGood && consistentSupernaturalPurpose)

/-- Sufficient local test: fixing consistentSupernaturalPurpose = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalExpiatoryLegislationGate_blocked (competentLegislator : Bool) (deprivesSpiritualOrTemporalGood : Bool) :
    additionalExpiatoryLegislationGate competentLegislator deprivesSpiritualOrTemporalGood false = false := by
  cases competentLegislator <;> cases deprivesSpiritualOrTemporalGood <;> decide

/-- Prevention is primary purpose; not a conviction. -/
def preventiveRemedyPurpose (penalRemedy : Bool) : Bool :=
  penalRemedy

/-- Penance may substitute for or augment penalty. -/
def penanceReplacementOrAugmentationPurpose (penance : Bool) : Bool :=
  penance

end CanonLaw.BookVI.Canon1312
