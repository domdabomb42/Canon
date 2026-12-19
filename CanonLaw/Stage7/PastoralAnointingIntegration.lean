import CanonLaw.Core.Identity
import CanonLaw.Core.Acts
import CanonLaw.BookII.Canon530
import CanonLaw.BookIV.Canon1003

/-! Stage 7 Book II/IV bridge for the pastor's entrusted anointing function
and c.1003's pastoral duty/right. Identity and event are shared; priest status
and entrusted-faithful facts remain explicit. No sacramental-validity judgment
is inferred. -/
namespace CanonLaw.Stage7.PastoralAnointingIntegration

open CanonLaw.Ontology

structure PastoralAnointingCase where
  minister : PhysicalPersonId
  faithfulPerson : PhysicalPersonId
  anointingEvent : EventId
  parish : JurisdictionId
  isPastor : Bool
  entrustedParish : Bool
  priest : Bool
  faithfulEntrustedToPastoralCare : Bool
  reasonableCauseForOtherPriest : Bool
  consentAtLeastPresumed : Bool
  deriving Repr

def EntrustedAnointingFunctionByCanon530 (c : PastoralAnointingCase) : Bool :=
  CanonLaw.BookII.Canon530.viaticumAnointingBlessingEntrustedFunction
    c.isPastor c.entrustedParish

def PastoralAnointingDutyByCanon1003 (c : PastoralAnointingCase) : Bool :=
  CanonLaw.BookIV.Canon1003.pastoralAnointingDutyRight
    c.priest c.faithfulEntrustedToPastoralCare

def OtherPriestLiceityByCanon1003 (c : PastoralAnointingCase) : Bool :=
  CanonLaw.BookIV.Canon1003.otherPriestAnointingLiceity
    c.priest c.reasonableCauseForOtherPriest c.consentAtLeastPresumed

/-- The entrusted pastor function and c.1003 pastoral duty/right coincide for
the identified faithful person and event when the separate premises hold. -/
theorem entrusted_pastor_function_and_pastoral_duty_coincide
    (c : PastoralAnointingCase)
    (pastor : c.isPastor = true)
    (parish : c.entrustedParish = true)
    (priest : c.priest = true)
    (faithful : c.faithfulEntrustedToPastoralCare = true) :
    EntrustedAnointingFunctionByCanon530 c = true ∧
      PastoralAnointingDutyByCanon1003 c = true := by
  simp [EntrustedAnointingFunctionByCanon530,
    CanonLaw.BookII.Canon530.viaticumAnointingBlessingEntrustedFunction,
    PastoralAnointingDutyByCanon1003,
    CanonLaw.BookIV.Canon1003.pastoralAnointingDutyRight,
    pastor, parish, priest, faithful]

/-- Another priest's local liceity route does not transfer the pastor's
entrusted function or pastoral duty to that minister. -/
theorem other_priest_liceity_does_not_transfer_pastor_function
    (c : PastoralAnointingCase)
    (notPastor : c.isPastor = false)
    (notEntrusted : c.entrustedParish = false)
    (priest : c.priest = true)
    (cause : c.reasonableCauseForOtherPriest = true)
    (consent : c.consentAtLeastPresumed = true)
    (notEntrustedFaithful : c.faithfulEntrustedToPastoralCare = false) :
    OtherPriestLiceityByCanon1003 c = true ∧
      EntrustedAnointingFunctionByCanon530 c = false ∧
      PastoralAnointingDutyByCanon1003 c = false := by
  simp [OtherPriestLiceityByCanon1003,
    CanonLaw.BookIV.Canon1003.otherPriestAnointingLiceity,
    EntrustedAnointingFunctionByCanon530,
    CanonLaw.BookII.Canon530.viaticumAnointingBlessingEntrustedFunction,
    PastoralAnointingDutyByCanon1003,
    CanonLaw.BookIV.Canon1003.pastoralAnointingDutyRight,
    notPastor, notEntrusted, priest, cause, consent, notEntrustedFaithful]

/-- Concrete positive pastoral case; the theorem makes no validity claim. -/
theorem pastoral_anointing_positive_case :
    let c : PastoralAnointingCase := {
      minister := ⟨"pastor-1"⟩
      faithfulPerson := ⟨"faithful-1"⟩
      anointingEvent := ⟨"anointing-event-1"⟩
      parish := ⟨"parish-1"⟩
      isPastor := true
      entrustedParish := true
      priest := true
      faithfulEntrustedToPastoralCare := true
      reasonableCauseForOtherPriest := false
      consentAtLeastPresumed := true
    }
    EntrustedAnointingFunctionByCanon530 c = true ∧
      PastoralAnointingDutyByCanon1003 c = true := by
  decide

end CanonLaw.Stage7.PastoralAnointingIntegration
