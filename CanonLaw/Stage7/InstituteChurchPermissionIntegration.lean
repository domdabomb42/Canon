import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookII.Canon611
import CanonLaw.BookIV.Canon1215

/-! Stage 7 Book II/IV bridge for one religious institute and proposed
church. The institute's right to church and sacred ministry is kept distinct
from express written construction consent and the additional prior-house
permission required for an institute establishing its church. -/
namespace CanonLaw.Stage7.InstituteChurchPermissionIntegration

open CanonLaw.Ontology

structure InstituteChurchCase where
  institute : JuridicPersonId
  church : JuridicPersonId
  event : EventId
  bishopConsentedToInstitute : Bool
  clericalInstitute : Bool
  instituteLegalRequirementsObserved : Bool
  expressWrittenChurchConstructionConsent : Bool
  religiousInstitute : Bool
  establishingChurch : Bool
  priorHouseConsent : Bool

def ChurchMinistryRightByCanon611 (c : InstituteChurchCase) : Bool :=
  CanonLaw.BookII.Canon611.clericalInstituteChurchMinistryRight
    c.bishopConsentedToInstitute c.clericalInstitute
    c.instituteLegalRequirementsObserved

def ConstructionPermissionByCanon1215 (c : InstituteChurchCase) : Bool :=
  CanonLaw.BookIV.Canon1215.constructionPermissionGate
    c.expressWrittenChurchConstructionConsent

def AdditionalHousePermissionByCanon1215 (c : InstituteChurchCase) : Bool :=
  CanonLaw.BookIV.Canon1215.religiousChurchAdditionalPermissionDuty
    c.religiousInstitute c.establishingChurch c.priorHouseConsent

/-- The c.611 institute-right gate and c.1215's construction and house
permission gates can all pass for the same institute and church when their
separate consent conditions hold. -/
theorem institute_right_and_construction_permissions_compose
    (c : InstituteChurchCase)
    (bishopConsent : c.bishopConsentedToInstitute = true)
    (clerical : c.clericalInstitute = true)
    (requirements : c.instituteLegalRequirementsObserved = true)
    (writtenConstructionConsent : c.expressWrittenChurchConstructionConsent = true)
    (religious : c.religiousInstitute = true)
    (establishing : c.establishingChurch = true)
    (houseConsent : c.priorHouseConsent = true) :
    ChurchMinistryRightByCanon611 c = true ∧
      ConstructionPermissionByCanon1215 c = true ∧
      AdditionalHousePermissionByCanon1215 c = true := by
  simp [ChurchMinistryRightByCanon611,
    CanonLaw.BookII.Canon611.clericalInstituteChurchMinistryRight,
    ConstructionPermissionByCanon1215,
    CanonLaw.BookIV.Canon1215.constructionPermissionGate,
    AdditionalHousePermissionByCanon1215,
    CanonLaw.BookIV.Canon1215.religiousChurchAdditionalPermissionDuty,
    bishopConsent, clerical, requirements, writtenConstructionConsent,
    religious, establishing, houseConsent]

/-- The c.611 institute right does not itself supply the separate written
construction consent or prior-house consent required by c.1215. -/
theorem institute_right_without_church_permissions_is_insufficient
    (c : InstituteChurchCase)
    (bishopConsent : c.bishopConsentedToInstitute = true)
    (clerical : c.clericalInstitute = true)
    (requirements : c.instituteLegalRequirementsObserved = true)
    (noWrittenConstructionConsent :
      c.expressWrittenChurchConstructionConsent = false)
    (religious : c.religiousInstitute = true)
    (establishing : c.establishingChurch = true)
    (noHouseConsent : c.priorHouseConsent = false) :
    ChurchMinistryRightByCanon611 c = true ∧
      ConstructionPermissionByCanon1215 c = false ∧
      AdditionalHousePermissionByCanon1215 c = false := by
  simp [ChurchMinistryRightByCanon611,
    CanonLaw.BookII.Canon611.clericalInstituteChurchMinistryRight,
    ConstructionPermissionByCanon1215,
    CanonLaw.BookIV.Canon1215.constructionPermissionGate,
    AdditionalHousePermissionByCanon1215,
    CanonLaw.BookIV.Canon1215.religiousChurchAdditionalPermissionDuty,
    bishopConsent, clerical, requirements, noWrittenConstructionConsent,
    religious, establishing, noHouseConsent]

/-- Concrete insufficient-permission counterexample for one church project. -/
theorem institute_right_counterexample_to_permission :
    let c : InstituteChurchCase := {
      institute := ⟨"clerical-institute-1"⟩
      church := ⟨"institute-church-1"⟩
      event := ⟨"church-project-1"⟩
      bishopConsentedToInstitute := true
      clericalInstitute := true
      instituteLegalRequirementsObserved := true
      expressWrittenChurchConstructionConsent := false
      religiousInstitute := true
      establishingChurch := true
      priorHouseConsent := false
    }
    ChurchMinistryRightByCanon611 c = true ∧
      ConstructionPermissionByCanon1215 c = false ∧
      AdditionalHousePermissionByCanon1215 c = false := by
  decide

end CanonLaw.Stage7.InstituteChurchPermissionIntegration
