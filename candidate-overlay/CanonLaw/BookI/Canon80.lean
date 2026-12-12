import Std

namespace CanonLaw.BookI.Canon80

/- Canon 80: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§2–3: individual renunciation authority limited. -/
def physicalMayRenounce (physical : Bool) (soleBenefit : Bool) (juridicOrPlaceThingPrivilege : Bool) : Bool :=
  (physical && soleBenefit && (!juridicOrPlaceThingPrivilege))

/-- Sufficient local test: fixing juridicOrPlaceThingPrivilege = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem physicalMayRenounce_blocked (physical : Bool) (soleBenefit : Bool) :
    physicalMayRenounce physical soleBenefit true = false := by
  cases physical <;> cases soleBenefit <;> decide

/-- §3: juridic person cannot renounce to detriment of Church/others. -/
def juridicMayRenounce (juridic : Bool) (ownPrivilege : Bool) (harmsChurchOrOthers : Bool) : Bool :=
  (juridic && ownPrivilege && (!harmsChurchOrOthers))

/-- Sufficient local test: fixing harmsChurchOrOthers = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem juridicMayRenounce_blocked (juridic : Bool) (ownPrivilege : Bool) :
    juridicMayRenounce juridic ownPrivilege true = false := by
  cases juridic <;> cases ownPrivilege <;> decide

/-- §1: competent acceptance necessary, no waiver inferred from attempt alone. -/
def renunciationCessation (renunciationAuthorized : Bool) (acceptedByCompetent : Bool) : Bool :=
  (renunciationAuthorized && acceptedByCompetent)

/-- Sufficient local test: fixing acceptedByCompetent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem renunciationCessation_blocked (renunciationAuthorized : Bool) :
    renunciationCessation renunciationAuthorized false = false := by
  cases renunciationAuthorized <;> decide

/-- §3: express prohibition distinct from nonacceptance by authority. -/
def individualRenunciationBar (individual : Bool) (juridicPersonPrivilege : Bool) (dignityOfPlaceOrThing : Bool) : Bool :=
  (individual && (juridicPersonPrivilege || dignityOfPlaceOrThing))

/-- Sufficient local test: fixing individual = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem individualRenunciationBar_blocked (juridicPersonPrivilege : Bool) (dignityOfPlaceOrThing : Bool) :
    individualRenunciationBar false juridicPersonPrivilege dignityOfPlaceOrThing = false := by
  cases juridicPersonPrivilege <;> cases dignityOfPlaceOrThing <;> decide

/-- Sufficient local test: fixing individual = true, dignityOfPlaceOrThing = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem individualRenunciationBar_sufficient (juridicPersonPrivilege : Bool) :
    individualRenunciationBar true juridicPersonPrivilege true = true := by
  cases juridicPersonPrivilege <;> decide

/-- §3: adverse renunciation barred. -/
def juridicRenunciationBar (juridicHolder : Bool) (detrimentChurch : Bool) (detrimentOthers : Bool) : Bool :=
  (juridicHolder && (detrimentChurch || detrimentOthers))

/-- Sufficient local test: fixing juridicHolder = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem juridicRenunciationBar_blocked (detrimentChurch : Bool) (detrimentOthers : Bool) :
    juridicRenunciationBar false detrimentChurch detrimentOthers = false := by
  cases detrimentChurch <;> cases detrimentOthers <;> decide

/-- Sufficient local test: fixing juridicHolder = true, detrimentOthers = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem juridicRenunciationBar_sufficient (detrimentChurch : Bool) :
    juridicRenunciationBar true detrimentChurch true = true := by
  cases detrimentChurch <;> decide

end CanonLaw.BookI.Canon80
