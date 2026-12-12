import Std

namespace CanonLaw.BookIV.Canon1143

/- Canon 1143: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: dissolution upon new marriage, other requirements separately. -/
def paulineDissolutionTrigger (bothInitiallyUnbaptized : Bool) (oneBaptized : Bool) (otherDeparts : Bool) (newMarriageContracted : Bool) : Bool :=
  (bothInitiallyUnbaptized && oneBaptized && otherDeparts && newMarriageContracted)

/-- Sufficient local test: fixing newMarriageContracted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem paulineDissolutionTrigger_blocked (bothInitiallyUnbaptized : Bool) (oneBaptized : Bool) (otherDeparts : Bool) :
    paulineDissolutionTrigger bothInitiallyUnbaptized oneBaptized otherDeparts false = false := by
  cases bothInitiallyUnbaptized <;> cases oneBaptized <;> cases otherDeparts <;> decide

/-- p2: Juridical departure for Pauline privilege; exception when convert gave just cause after baptism. -/
def paulineDepartureClassification (otherUnbaptized : Bool) (refusesCohabitation : Bool) (refusesPeaceWithoutOffense : Bool) (convertGaveJustCauseAfterBaptism : Bool) : Bool :=
  (otherUnbaptized && (refusesCohabitation || refusesPeaceWithoutOffense) && (!convertGaveJustCauseAfterBaptism))

/-- Sufficient local test: fixing convertGaveJustCauseAfterBaptism = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem paulineDepartureClassification_blocked (otherUnbaptized : Bool) (refusesCohabitation : Bool) (refusesPeaceWithoutOffense : Bool) :
    paulineDepartureClassification otherUnbaptized refusesCohabitation refusesPeaceWithoutOffense true = false := by
  cases otherUnbaptized <;> cases refusesCohabitation <;> cases refusesPeaceWithoutOffense <;> decide

/-- Sufficient local test: fixing otherUnbaptized = true, refusesPeaceWithoutOffense = true, convertGaveJustCauseAfterBaptism = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem paulineDepartureClassification_sufficient (refusesCohabitation : Bool) :
    paulineDepartureClassification true refusesCohabitation true false = true := by
  cases refusesCohabitation <;> decide

end CanonLaw.BookIV.Canon1143
