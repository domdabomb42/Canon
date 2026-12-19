import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookII.Canon638
import CanonLaw.BookV.Canon1292

/-! Stage 7 Book II/V bridge for one alienation of ecclesiastical goods.
Canon 1292's value-band and consent route composes with c.638's institute
alienation gate, while superior writing, special-goods permission, and local
Ordinary consent remain separate conditions. -/
namespace CanonLaw.Stage7.AlienationPermissionIntegration

open CanonLaw.Ontology

structure AlienationCase where
  juridicPerson : JuridicPersonId
  goods : EventId
  withinRegionalValueBand : Bool
  subjectToDiocesanBishop : Bool
  noCanon638Exception : Bool
  financeCouncilConsent : Bool
  consultorsConsent : Bool
  interestedPartiesConsent : Bool
  coveredTransaction : Bool
  superiorWrittenPermission : Bool
  specialGoodsOrAboveLimit : Bool
  holySeePermission : Bool
  diocesanRightOrCanon615 : Bool
  localOrdinaryWrittenConsent : Bool

def DiocesanAlienationConsentByCanon1292 (c : AlienationCase) : Bool :=
  CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate
    c.withinRegionalValueBand c.subjectToDiocesanBishop
    c.noCanon638Exception c.financeCouncilConsent c.consultorsConsent
    c.interestedPartiesConsent

def InstituteAlienationGateByCanon638 (c : AlienationCase) : Bool :=
  CanonLaw.BookII.Canon638.alienationGate c.coveredTransaction
    c.superiorWrittenPermission c.financeCouncilConsent
    c.specialGoodsOrAboveLimit c.holySeePermission
    c.diocesanRightOrCanon615 c.localOrdinaryWrittenConsent

/-- For the same identified goods, c.1292's diocesan consent route and c.638's
institute transaction gate can both pass when all shared and additional
conditions are explicitly satisfied. -/
theorem diocesan_and_institute_alienation_gates_compose
    (c : AlienationCase)
    (withinBand : c.withinRegionalValueBand = true)
    (subject : c.subjectToDiocesanBishop = true)
    (noException : c.noCanon638Exception = true)
    (financeConsent : c.financeCouncilConsent = true)
    (consultors : c.consultorsConsent = true)
    (interested : c.interestedPartiesConsent = true)
    (covered : c.coveredTransaction = true)
    (superiorWriting : c.superiorWrittenPermission = true)
    (specialGoods : c.specialGoodsOrAboveLimit = true)
    (holySee : c.holySeePermission = true)
    (diocesanRight : c.diocesanRightOrCanon615 = true)
    (ordinaryWriting : c.localOrdinaryWrittenConsent = true) :
    DiocesanAlienationConsentByCanon1292 c = true ∧
      InstituteAlienationGateByCanon638 c = true := by
  simp [DiocesanAlienationConsentByCanon1292,
    CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate,
    InstituteAlienationGateByCanon638,
    CanonLaw.BookII.Canon638.alienationGate, withinBand, subject,
    noException, financeConsent, consultors, interested, covered,
    superiorWriting, specialGoods, holySee, diocesanRight, ordinaryWriting]

/-- Passing c.1292's diocesan consent route does not replace c.638's Holy See
permission condition for special goods or transactions above the threshold. -/
theorem diocesan_consent_without_holy_see_permission_is_insufficient
    (c : AlienationCase)
    (withinBand : c.withinRegionalValueBand = true)
    (subject : c.subjectToDiocesanBishop = true)
    (noException : c.noCanon638Exception = true)
    (financeConsent : c.financeCouncilConsent = true)
    (consultors : c.consultorsConsent = true)
    (interested : c.interestedPartiesConsent = true)
    (covered : c.coveredTransaction = true)
    (superiorWriting : c.superiorWrittenPermission = true)
    (specialGoods : c.specialGoodsOrAboveLimit = true)
    (noHolySee : c.holySeePermission = false)
    (diocesanRight : c.diocesanRightOrCanon615 = false) :
    DiocesanAlienationConsentByCanon1292 c = true ∧
      InstituteAlienationGateByCanon638 c = false := by
  simp [DiocesanAlienationConsentByCanon1292,
    CanonLaw.BookV.Canon1292.diocesanAlienationConsentGate,
    InstituteAlienationGateByCanon638,
    CanonLaw.BookII.Canon638.alienationGate, withinBand, subject,
    noException, financeConsent, consultors, interested, covered,
    superiorWriting, specialGoods, noHolySee, diocesanRight]

/-- Concrete combined alienation-permission case. -/
theorem alienation_positive_case :
    let c : AlienationCase := {
      juridicPerson := ⟨"religious-institute-2"⟩
      goods := ⟨"alienation-event-1"⟩
      withinRegionalValueBand := true
      subjectToDiocesanBishop := true
      noCanon638Exception := true
      financeCouncilConsent := true
      consultorsConsent := true
      interestedPartiesConsent := true
      coveredTransaction := true
      superiorWrittenPermission := true
      specialGoodsOrAboveLimit := true
      holySeePermission := true
      diocesanRightOrCanon615 := true
      localOrdinaryWrittenConsent := true
    }
    DiocesanAlienationConsentByCanon1292 c = true ∧
      InstituteAlienationGateByCanon638 c = true := by
  decide

end CanonLaw.Stage7.AlienationPermissionIntegration
