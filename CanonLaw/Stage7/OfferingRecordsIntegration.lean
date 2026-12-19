import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookIV.Canon958
import CanonLaw.BookV.Canon1307

/-! Stage 7 Book IV/V recordkeeping bridge for mass offerings included among
pious foundation obligations. The annual book inspection, special mass-offering
register, and separate foundation-obligation record remain distinct duties. -/
namespace CanonLaw.Stage7.OfferingRecordsIntegration

open CanonLaw.Ontology

structure OfferingRecordsCase where
  pastorOrRector : PhysicalPersonId
  parishOrInstitution : JuridicPersonId
  recordYear : EventId
  piousFoundationObligations : Bool
  includesMassOfferings : Bool
  regularlyReceivesMassOfferings : Bool
  ordinaryOrDelegateInspects : Bool

def FoundationRecordDutyByCanon1307 (c : OfferingRecordsCase) : Bool :=
  CanonLaw.BookV.Canon1307.separateObligationRecordDuty
    true (c.piousFoundationObligations && c.includesMassOfferings)

def MassOfferingRegisterDutyByCanon958 (c : OfferingRecordsCase) : Bool :=
  CanonLaw.BookIV.Canon958.massOfferingRegisterDuty
    true c.regularlyReceivesMassOfferings

def AnnualOfferingRegisterInspectionByCanon958
    (c : OfferingRecordsCase) : Bool :=
  CanonLaw.BookIV.Canon958.annualBookInspection
    c.ordinaryOrDelegateInspects c.regularlyReceivesMassOfferings

/-- For one pastor/rector and record year, pious foundation obligations that
include regularly received mass offerings require both the separate c.1307
obligation record and c.958 mass-offering register/inspection routes. -/
theorem mass_offerings_receive_both_record_routes
    (c : OfferingRecordsCase)
    (obligations : c.piousFoundationObligations = true)
    (includes : c.includesMassOfferings = true)
    (regular : c.regularlyReceivesMassOfferings = true)
    (inspection : c.ordinaryOrDelegateInspects = true) :
    FoundationRecordDutyByCanon1307 c = true ∧
      MassOfferingRegisterDutyByCanon958 c = true ∧
      AnnualOfferingRegisterInspectionByCanon958 c = true := by
  simp [FoundationRecordDutyByCanon1307,
    CanonLaw.BookV.Canon1307.separateObligationRecordDuty,
    MassOfferingRegisterDutyByCanon958,
    CanonLaw.BookIV.Canon958.massOfferingRegisterDuty,
    AnnualOfferingRegisterInspectionByCanon958,
    CanonLaw.BookIV.Canon958.annualBookInspection, obligations, regular,
    includes, inspection]

/-- The c.1307 record duty does not by itself activate the mass-offering
register when no mass offerings are regularly received. -/
theorem foundation_record_does_not_imply_mass_register
    (c : OfferingRecordsCase)
    (obligations : c.piousFoundationObligations = true)
    (includes : c.includesMassOfferings = true)
    (notRegular : c.regularlyReceivesMassOfferings = false) :
    FoundationRecordDutyByCanon1307 c = true ∧
      MassOfferingRegisterDutyByCanon958 c = false := by
  simp [FoundationRecordDutyByCanon1307,
    CanonLaw.BookV.Canon1307.separateObligationRecordDuty,
    MassOfferingRegisterDutyByCanon958,
    CanonLaw.BookIV.Canon958.massOfferingRegisterDuty, obligations, includes,
    notRegular]

/-- Concrete combined recordkeeping case. -/
theorem mass_offering_records_positive_case :
    let c : OfferingRecordsCase := {
      pastorOrRector := ⟨"rector-2"⟩
      parishOrInstitution := ⟨"institution-2"⟩
      recordYear := ⟨"record-year-1"⟩
      piousFoundationObligations := true
      includesMassOfferings := true
      regularlyReceivesMassOfferings := true
      ordinaryOrDelegateInspects := true
    }
    FoundationRecordDutyByCanon1307 c = true ∧
      MassOfferingRegisterDutyByCanon958 c = true ∧
      AnnualOfferingRegisterInspectionByCanon958 c = true := by
  decide

end CanonLaw.Stage7.OfferingRecordsIntegration
