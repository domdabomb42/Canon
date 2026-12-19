import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookII.Canon264
import CanonLaw.BookV.Canon1266

/-! Stage 7 Book II/V bridge for two collection-related competences held by
one identified ordinary. Seminary tax competence and authority to order a
church collection remain distinct; collection remittance is downstream of an
actual special collection. -/
namespace CanonLaw.Stage7.CollectionCompetenceIntegration

open CanonLaw.Ontology

structure CollectionCompetenceCase where
  ordinary : PhysicalPersonId
  seminary : JuridicPersonId
  church : JuridicPersonId
  event : EventId
  isBishop : Bool
  seminaryInOwnDiocese : Bool
  seminaryNeedsTax : Bool
  isLocalOrdinary : Bool
  churchHabituallyOpen : Bool
  specialCollectionOrdered : Bool

def SeminaryTaxCompetenceByCanon264 (c : CollectionCompetenceCase) : Bool :=
  CanonLaw.BookII.Canon264.seminaryTaxCompetence
    c.isBishop c.seminaryInOwnDiocese c.seminaryNeedsTax

def SpecialCollectionCompetenceByCanon1266 (c : CollectionCompetenceCase) : Bool :=
  CanonLaw.BookV.Canon1266.specialCollectionCompetence
    c.isLocalOrdinary c.churchHabituallyOpen

def CollectionRemittanceDutyByCanon1266 (c : CollectionCompetenceCase) : Bool :=
  CanonLaw.BookV.Canon1266.collectionRemittanceDuty
    c.specialCollectionOrdered

/-- With one identified ordinary classified as bishop/local ordinary, both
competences can hold under their own factual conditions. The c.1266 remittance
duty follows only when the special collection is actually ordered. -/
theorem distinct_competences_and_remittance_route
    (c : CollectionCompetenceCase)
    (bishop : c.isBishop = true)
    (ownDiocese : c.seminaryInOwnDiocese = true)
    (needs : c.seminaryNeedsTax = true)
    (localOrdinary : c.isLocalOrdinary = true)
    (openChurch : c.churchHabituallyOpen = true)
    (collectionOrdered : c.specialCollectionOrdered = true) :
    SeminaryTaxCompetenceByCanon264 c = true ∧
      SpecialCollectionCompetenceByCanon1266 c = true ∧
      CollectionRemittanceDutyByCanon1266 c = true := by
  simp [SeminaryTaxCompetenceByCanon264,
    CanonLaw.BookII.Canon264.seminaryTaxCompetence,
    SpecialCollectionCompetenceByCanon1266,
    CanonLaw.BookV.Canon1266.specialCollectionCompetence,
    CollectionRemittanceDutyByCanon1266,
    CanonLaw.BookV.Canon1266.collectionRemittanceDuty,
    bishop, ownDiocese, needs, localOrdinary, openChurch, collectionOrdered]

/-- Seminary tax competence alone does not authorize a c.1266 special
collection where the church is not habitually open. -/
theorem seminary_tax_power_does_not_supply_collection_competence
    (c : CollectionCompetenceCase)
    (bishop : c.isBishop = true)
    (ownDiocese : c.seminaryInOwnDiocese = true)
    (needs : c.seminaryNeedsTax = true)
    (localOrdinary : c.isLocalOrdinary = true)
    (notOpen : c.churchHabituallyOpen = false) :
    SeminaryTaxCompetenceByCanon264 c = true ∧
      SpecialCollectionCompetenceByCanon1266 c = false := by
  simp [SeminaryTaxCompetenceByCanon264,
    CanonLaw.BookII.Canon264.seminaryTaxCompetence,
    SpecialCollectionCompetenceByCanon1266,
    CanonLaw.BookV.Canon1266.specialCollectionCompetence,
    bishop, ownDiocese, needs, localOrdinary, notOpen]

/-- A collection may be competent independently of whether a seminary tax is
needed; the two fiscal powers do not imply one another. -/
theorem collection_competence_does_not_imply_seminary_tax_need
    (c : CollectionCompetenceCase)
    (notBishop : c.isBishop = false)
    (localOrdinary : c.isLocalOrdinary = true)
    (openChurch : c.churchHabituallyOpen = true) :
    SeminaryTaxCompetenceByCanon264 c = false ∧
      SpecialCollectionCompetenceByCanon1266 c = true := by
  simp [SeminaryTaxCompetenceByCanon264,
    CanonLaw.BookII.Canon264.seminaryTaxCompetence,
    SpecialCollectionCompetenceByCanon1266,
    CanonLaw.BookV.Canon1266.specialCollectionCompetence,
    notBishop, localOrdinary, openChurch]

/-- Concrete positive same-ordinary and same collection case. -/
theorem collection_competence_positive_case :
    let c : CollectionCompetenceCase := {
      ordinary := ⟨"ordinary-1"⟩
      seminary := ⟨"seminary-2"⟩
      church := ⟨"church-2"⟩
      event := ⟨"collection-event-1"⟩
      isBishop := true
      seminaryInOwnDiocese := true
      seminaryNeedsTax := true
      isLocalOrdinary := true
      churchHabituallyOpen := true
      specialCollectionOrdered := true
    }
    SeminaryTaxCompetenceByCanon264 c = true ∧
      SpecialCollectionCompetenceByCanon1266 c = true ∧
      CollectionRemittanceDutyByCanon1266 c = true := by
  decide

end CanonLaw.Stage7.CollectionCompetenceIntegration
