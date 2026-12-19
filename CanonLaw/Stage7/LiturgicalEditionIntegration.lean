import CanonLaw.Core.Acts
import CanonLaw.BookIII.Canon826
import CanonLaw.BookIV.Canon838

/-! Stage 7 Book III/IV bridge for one identified liturgical edition. The
common c.826 reprint/scope gates are composed with the c.838 translation or
adaptation route. Translation confirmation and adaptation recognition remain
different predicates. No law-in-force or source-version conclusion is made. -/
namespace CanonLaw.Stage7.LiturgicalEditionIntegration

open CanonLaw.Ontology

inductive EditionKind where
  | translation
  | adaptation
  deriving DecidableEq, Repr

structure LiturgicalEditionCase where
  edition : EventId
  kind : EditionKind
  isLiturgicalBook : Bool
  ordinaryAttestsConformity : Bool
  conferenceApprovesTranslation : Bool
  romanConfirmsTranslation : Bool
  conferenceApprovesAdaptation : Bool
  adaptationAccordingToLaw : Bool
  apostolicRecognizesAdaptation : Bool

def Canon838EditionRoute (e : LiturgicalEditionCase) : Bool :=
  match e.kind with
  | .translation =>
      CanonLaw.BookIV.Canon838.translationPublicationGate
        e.conferenceApprovesTranslation e.romanConfirmsTranslation
  | .adaptation =>
      CanonLaw.BookIV.Canon838.adaptationRecognitionGate
        e.conferenceApprovesAdaptation e.adaptationAccordingToLaw
        e.apostolicRecognizesAdaptation

def LiturgicalEditionPublicationGate (e : LiturgicalEditionCase) : Bool :=
  CanonLaw.BookIII.Canon826.liturgicalBookRuleDuty e.isLiturgicalBook &&
    CanonLaw.BookIII.Canon826.liturgicalReprintGate e.ordinaryAttestsConformity &&
    Canon838EditionRoute e

theorem translation_publication_gate_requires_roman_confirmation
    (e : LiturgicalEditionCase) (translation : e.kind = .translation)
    (gate : LiturgicalEditionPublicationGate e = true) :
    e.romanConfirmsTranslation = true := by
  cases e with
  | mk edition kind isLiturgicalBook ordinaryAttestsConformity
      conferenceApprovesTranslation romanConfirmsTranslation
      conferenceApprovesAdaptation adaptationAccordingToLaw
      apostolicRecognizesAdaptation =>
    cases kind with
    | translation =>
        simp [LiturgicalEditionPublicationGate, Canon838EditionRoute,
          CanonLaw.BookIII.Canon826.liturgicalBookRuleDuty,
          CanonLaw.BookIII.Canon826.liturgicalReprintGate,
          CanonLaw.BookIV.Canon838.translationPublicationGate] at gate
        exact gate.2.2
    | adaptation => cases translation

/-- Positive translation case: c.826's reprint attestation and the c.838
conference approval plus Roman confirmation all hold for one edition event. -/
theorem approved_translation_uses_both_books :
    let e : LiturgicalEditionCase := {
      edition := ⟨"translation-edition-1"⟩
      kind := .translation
      isLiturgicalBook := true
      ordinaryAttestsConformity := true
      conferenceApprovesTranslation := true
      romanConfirmsTranslation := true
      conferenceApprovesAdaptation := false
      adaptationAccordingToLaw := false
      apostolicRecognizesAdaptation := false
    }
    LiturgicalEditionPublicationGate e = true := by
  decide

/-- Counterexample preserving the two c.838 routes: an adaptation can pass its
recognition route while the translation route fails for lack of Roman
confirmation. This does not treat recognition as confirmation. -/
theorem adaptation_recognition_is_not_translation_confirmation :
    let e : LiturgicalEditionCase := {
      edition := ⟨"adaptation-edition-1"⟩
      kind := .adaptation
      isLiturgicalBook := true
      ordinaryAttestsConformity := true
      conferenceApprovesTranslation := true
      romanConfirmsTranslation := false
      conferenceApprovesAdaptation := true
      adaptationAccordingToLaw := true
      apostolicRecognizesAdaptation := true
    }
    LiturgicalEditionPublicationGate e = true ∧
      CanonLaw.BookIV.Canon838.translationPublicationGate
        e.conferenceApprovesTranslation e.romanConfirmsTranslation = false := by
  decide

/-- Negative case: an adaptation without the required recognition fails the
composed edition gate even when the other listed local inputs are present. -/
theorem adaptation_without_recognition_is_blocked :
    let e : LiturgicalEditionCase := {
      edition := ⟨"adaptation-edition-2"⟩
      kind := .adaptation
      isLiturgicalBook := true
      ordinaryAttestsConformity := true
      conferenceApprovesTranslation := false
      romanConfirmsTranslation := false
      conferenceApprovesAdaptation := true
      adaptationAccordingToLaw := true
      apostolicRecognizesAdaptation := false
    }
    LiturgicalEditionPublicationGate e = false := by
  decide

end CanonLaw.Stage7.LiturgicalEditionIntegration
