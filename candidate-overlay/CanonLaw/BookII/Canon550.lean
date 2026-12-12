import Std

namespace CanonLaw.BookII.Canon550

/- Canon 550: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: exception. -/
def vicarAlternativeResidenceGate (localOrdinaryPermission : Bool) (justCause : Bool) (noPastoralDetriment : Bool) : Bool :=
  (localOrdinaryPermission && justCause && noPastoralDetriment)

/-- Sufficient local test: fixing noPastoralDetriment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicarAlternativeResidenceGate_blocked (localOrdinaryPermission : Bool) (justCause : Bool) :
    vicarAlternativeResidenceGate localOrdinaryPermission justCause false = false := by
  cases localOrdinaryPermission <;> cases justCause <;> decide

/-- [p2] Foster common life where possible. -/
def vicarCommonLifePromotion (localOrdinary : Bool) (feasibleCommonLife : Bool) : Bool :=
  (localOrdinary && feasibleCommonLife)

/-- Sufficient local test: fixing feasibleCommonLife = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicarCommonLifePromotion_blocked (localOrdinary : Bool) :
    vicarCommonLifePromotion localOrdinary false = false := by
  cases localOrdinary <;> decide

/-- [p3] Same vacation right as pastor. -/
def vicarVacationParity (parochialVicar : Bool) : Bool :=
  parochialVicar

end CanonLaw.BookII.Canon550
