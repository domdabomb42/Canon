import Std

namespace CanonLaw.BookIV.Canon1161

/- Canon 1161: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1 and 3: grant context; consent and impediments separately. -/
def sanationGrantGate (competentAuthority : Bool) (invalidMarriage : Bool) (probablePerseverance : Bool) : Bool :=
  (competentAuthority && invalidMarriage && probablePerseverance)

/-- Sufficient local test: fixing probablePerseverance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sanationGrantGate_blocked (competentAuthority : Bool) (invalidMarriage : Bool) :
    sanationGrantGate competentAuthority invalidMarriage false = false := by
  cases competentAuthority <;> cases invalidMarriage <;> decide

/-- p2: Temporal event for convalidation; distinct retroactivity. -/
def sanationConvalidationAtGrant (validSanationGranted : Bool) : Bool :=
  validSanationGranted

/-- p2: Canonical effects back to celebration by default. -/
def sanationDefaultRetroactivity (validSanationGranted : Bool) (expressOtherProvision : Bool) : Bool :=
  (validSanationGranted && (!expressOtherProvision))

/-- Sufficient local test: fixing expressOtherProvision = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sanationDefaultRetroactivity_blocked (validSanationGranted : Bool) :
    sanationDefaultRetroactivity validSanationGranted true = false := by
  cases validSanationGranted <;> decide

/-- p3: Grant condition, not proof of consent. -/
def sanationPerseveranceProbabilityGate (probableBothWishToPersevere : Bool) : Bool :=
  probableBothWishToPersevere

/-- Convalidation without renewal; includes applicable dispensations and retroactive canonical effects, subject to §§2–3 and 1162–65. -/
def sanationEffectClassification (validSanationGranted : Bool) : Bool :=
  validSanationGranted

end CanonLaw.BookIV.Canon1161
