import Std

namespace CanonLaw.BookVI.Canon1327

/- Canon 1327: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- May establish additional circumstances. -/
def particularMitigationNormCompetence (particularLaw : Bool) (additionalExcusingMitigatingAggravatingCircumstance : Bool) : Bool :=
  (particularLaw && additionalExcusingMitigatingAggravatingCircumstance)

/-- Sufficient local test: fixing additionalExcusingMitigatingAggravatingCircumstance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem particularMitigationNormCompetence_blocked (particularLaw : Bool) :
    particularMitigationNormCompetence particularLaw false = false := by
  cases particularLaw <;> decide

/-- Additional excusing, mitigating or aggravating circumstances in precept itself. -/
def preceptCircumstanceCompetence (competentPrecept : Bool) (circumstanceAffectsItsPenalty : Bool) : Bool :=
  (competentPrecept && circumstanceAffectsItsPenalty)

/-- Sufficient local test: fixing circumstanceAffectsItsPenalty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preceptCircumstanceCompetence_blocked (competentPrecept : Bool) :
    preceptCircumstanceCompetence competentPrecept false = false := by
  cases competentPrecept <;> decide

end CanonLaw.BookVI.Canon1327
