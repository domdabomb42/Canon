import Std

namespace CanonLaw.BookIII.Canon749

/- Canon 749: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann747-755_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1,3: classification of definition, not proof of doctrine. -/
def papalInfallibleDefinitionGate (romanPontiff : Bool) (asUniversalTeacher : Bool) (faithOrMorals : Bool) (definitiveAct : Bool) (manifestlyEvident : Bool) : Bool :=
  (romanPontiff && asUniversalTeacher && faithOrMorals && definitiveAct && manifestlyEvident)

/-- Sufficient local test: fixing manifestlyEvident = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem papalInfallibleDefinitionGate_blocked (romanPontiff : Bool) (asUniversalTeacher : Bool) (faithOrMorals : Bool) (definitiveAct : Bool) :
    papalInfallibleDefinitionGate romanPontiff asUniversalTeacher faithOrMorals definitiveAct false = false := by
  cases romanPontiff <;> cases asUniversalTeacher <;> cases faithOrMorals <;> cases definitiveAct <;> decide

/-- §§2–3: conditions supplied. -/
def dispersedInfallibleTeachingGate (bishopsDispersed : Bool) (communionPreserved : Bool) (authenticWithPope : Bool) (faithOrMorals : Bool) (definitiveAgreement : Bool) (manifestlyEvident : Bool) : Bool :=
  (bishopsDispersed && communionPreserved && authenticWithPope && faithOrMorals && definitiveAgreement && manifestlyEvident)

/-- Sufficient local test: fixing manifestlyEvident = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dispersedInfallibleTeachingGate_blocked (bishopsDispersed : Bool) (communionPreserved : Bool) (authenticWithPope : Bool) (faithOrMorals : Bool) (definitiveAgreement : Bool) :
    dispersedInfallibleTeachingGate bishopsDispersed communionPreserved authenticWithPope faithOrMorals definitiveAgreement false = false := by
  cases bishopsDispersed <;> cases communionPreserved <;> cases authenticWithPope <;> cases faithOrMorals <;> cases definitiveAgreement <;> decide

/-- §§2–3: conciliar route omitted in earlier fragment. -/
def councilInfallibleDefinitionGate (ecumenicalCouncil : Bool) (bishopsTeachAndJudge : Bool) (faithOrMorals : Bool) (universalChurch : Bool) (definitiveDeclaration : Bool) (manifestlyEvident : Bool) : Bool :=
  (ecumenicalCouncil && bishopsTeachAndJudge && faithOrMorals && universalChurch && definitiveDeclaration && manifestlyEvident)

/-- Sufficient local test: fixing manifestlyEvident = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem councilInfallibleDefinitionGate_blocked (ecumenicalCouncil : Bool) (bishopsTeachAndJudge : Bool) (faithOrMorals : Bool) (universalChurch : Bool) (definitiveDeclaration : Bool) :
    councilInfallibleDefinitionGate ecumenicalCouncil bishopsTeachAndJudge faithOrMorals universalChurch definitiveDeclaration false = false := by
  cases ecumenicalCouncil <;> cases bishopsTeachAndJudge <;> cases faithOrMorals <;> cases universalChurch <;> cases definitiveDeclaration <;> decide

/-- §3: evidentiary threshold; no inference of actual falsity. -/
def infallibleDefinitionNotEstablished (manifestlyEvident : Bool) : Bool :=
  (!manifestlyEvident)

end CanonLaw.BookIII.Canon749
