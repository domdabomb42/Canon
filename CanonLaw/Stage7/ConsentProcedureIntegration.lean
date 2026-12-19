import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookI.Canon127
import CanonLaw.BookII.Canon627

/-! Stage 7 Book I/II cross-reference for one consent-requiring act. The
external c.627 input `consentObtainedAccordingTo127` is derived from c.127's
group-consent gate. This covers only the modeled group-consent condition; it
does not establish all requirements for valid consent or the act as a whole. -/
namespace CanonLaw.Stage7.ConsentProcedureIntegration

open CanonLaw.Ontology

structure ConsentProcedureCase where
  authority : PhysicalPersonId
  juridicPerson : JuridicPersonId
  act : EventId
  actRequiresConsent : Bool
  consentRequiredByCanon127 : Bool
  absoluteMajorityPresent : Bool

def ConsentObtainedByCanon127 (c : ConsentProcedureCase) : Bool :=
  CanonLaw.BookI.Canon127.groupConsentGate
    c.consentRequiredByCanon127 c.absoluteMajorityPresent

def ConsentConditionByCanon627 (c : ConsentProcedureCase) : Bool :=
  CanonLaw.BookII.Canon627.validConsentGate
    c.actRequiresConsent (ConsentObtainedByCanon127 c)

/-- Derive c.627's c.127-sourced consent input from the modeled c.127
group-consent gate for the same authority, juridic person, and act. -/
theorem canon127_group_consent_supplies_canon627_condition
    (c : ConsentProcedureCase)
    (actRequiresConsent : c.actRequiresConsent = true)
    (consentGate : ConsentObtainedByCanon127 c = true) :
    ConsentConditionByCanon627 c = true := by
  simp [ConsentConditionByCanon627,
    CanonLaw.BookII.Canon627.validConsentGate, actRequiresConsent,
    consentGate]

/-- When required group consent lacks the absolute majority, c.127's gate
fails and c.627's dependent consent condition fails with it. -/
theorem absent_majority_blocks_dependent_consent_condition
    (c : ConsentProcedureCase)
    (actRequiresConsent : c.actRequiresConsent = true)
    (consentRequired : c.consentRequiredByCanon127 = true)
    (noMajority : c.absoluteMajorityPresent = false) :
    ConsentObtainedByCanon127 c = false ∧
      ConsentConditionByCanon627 c = false := by
  constructor
  · simp [ConsentObtainedByCanon127,
      CanonLaw.BookI.Canon127.groupConsentGate, consentRequired, noMajority]
  · simp [ConsentConditionByCanon627,
      CanonLaw.BookII.Canon627.validConsentGate, ConsentObtainedByCanon127,
      CanonLaw.BookI.Canon127.groupConsentGate, actRequiresConsent,
      consentRequired, noMajority]

/-- Concrete positive group-consent case. -/
theorem group_consent_positive_case :
    let c : ConsentProcedureCase := {
      authority := ⟨"institute-superior-1"⟩
      juridicPerson := ⟨"institute-1"⟩
      act := ⟨"consent-act-1"⟩
      actRequiresConsent := true
      consentRequiredByCanon127 := true
      absoluteMajorityPresent := true
    }
    ConsentObtainedByCanon127 c = true ∧
      ConsentConditionByCanon627 c = true := by
  decide

end CanonLaw.Stage7.ConsentProcedureIntegration
