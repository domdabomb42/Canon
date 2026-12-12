import Std

namespace CanonLaw.BookVI.Canon1364

/- Canon 1364: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: offence-specific statutory ground, general liability rules separately. -/
def automaticExcommunicationGround (adjudicatedApostasy : Bool) (adjudicatedHeresy : Bool) (adjudicatedSchism : Bool) : Bool :=
  (adjudicatedApostasy || adjudicatedHeresy || adjudicatedSchism)

/-- Sufficient local test: fixing adjudicatedSchism = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem automaticExcommunicationGround_sufficient (adjudicatedApostasy : Bool) (adjudicatedHeresy : Bool) :
    automaticExcommunicationGround adjudicatedApostasy adjudicatedHeresy true = true := by
  cases adjudicatedApostasy <;> cases adjudicatedHeresy <;> decide

/-- Additional sanctions possible, including clerical dismissal where applicable. -/
def additionalApostasySanctionsGate (offence1364 : Bool) (longContemptOrGraveScandal : Bool) : Bool :=
  (offence1364 && longContemptOrGraveScandal)

/-- Sufficient local test: fixing longContemptOrGraveScandal = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalApostasySanctionsGate_blocked (offence1364 : Bool) :
    additionalApostasySanctionsGate offence1364 false = false := by
  cases offence1364 <;> decide

/-- Listed §§2–4 expiatory penalties may supplement automatic excommunication, office-loss rule preserved. -/
def apostasyAdditionalExpiatoryGate (offence1364 : Bool) (discretionaryAdditionalPenalty : Bool) : Bool :=
  (offence1364 && discretionaryAdditionalPenalty)

/-- Sufficient local test: fixing discretionaryAdditionalPenalty = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem apostasyAdditionalExpiatoryGate_blocked (offence1364 : Bool) :
    apostasyAdditionalExpiatoryGate offence1364 false = false := by
  cases offence1364 <;> decide

end CanonLaw.BookVI.Canon1364
