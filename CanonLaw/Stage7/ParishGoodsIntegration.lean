import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookII.Canon532
import CanonLaw.BookV.Canon1281
import CanonLaw.BookV.Canon1282
import CanonLaw.BookV.Canon1283
import CanonLaw.BookV.Canon1284
import CanonLaw.BookV.Canon1285
import CanonLaw.BookV.Canon1286
import CanonLaw.BookV.Canon1287
import CanonLaw.BookV.Canon1288

/-! Stage 7 Book II/V bridge. The pastor's representative parish-goods duty
is tied to one administrator, juridic person, and act. Office status does not
validate an extraordinary act or supply the distinct permission for public
civil litigation. -/
namespace CanonLaw.Stage7.ParishGoodsIntegration

open CanonLaw.Ontology

structure ParishGoodsCase where
  administrator : PhysicalPersonId
  parish : JuridicPersonId
  act : EventId
  isPastor : Bool
  entrustedParish : Bool
  hasLegitimateAdministrationTitle : Bool
  beforeBeginningFunction : Bool
  exceedsOrdinaryLimits : Bool
  hasPriorWrittenFaculty : Bool
  notLegitimatelyExemptFromAccounting : Bool
  movableGoods : Bool
  notStablePatrimony : Bool
  piousOrCharitablePurpose : Bool
  employsWorkers : Bool
  publicJuridicPersonLitigation : Bool
  ordinaryGaveWrittenLitigationPermission : Bool

def ParishGoodsDutyByCanon532 (c : ParishGoodsCase) : Bool :=
  CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty
    c.isPastor c.entrustedParish

def AdministrationDutyByCanon1282 (c : ParishGoodsCase) : Bool :=
  CanonLaw.BookV.Canon1282.administratorLegalDuty
    c.hasLegitimateAdministrationTitle

def InitialInventoryAndOathDutiesByCanon1283 (c : ParishGoodsCase) : Bool :=
  CanonLaw.BookV.Canon1283.priorInventoryDuty c.beforeBeginningFunction &&
    CanonLaw.BookV.Canon1283.priorOathDuty c.beforeBeginningFunction &&
    CanonLaw.BookV.Canon1283.inventoryPreparationDuty c.beforeBeginningFunction

def AnnualAdministrationDutiesByCanon1284 (c : ParishGoodsCase) : Bool :=
  CanonLaw.BookV.Canon1284.annualReportDuty c.hasLegitimateAdministrationTitle &&
    CanonLaw.BookV.Canon1284.diligentAdministrationDuty
      c.hasLegitimateAdministrationTitle

def AnnualAccountingDutyByCanon1287 (c : ParishGoodsCase) : Bool :=
  CanonLaw.BookV.Canon1287.annualAccountingDuty
    c.hasLegitimateAdministrationTitle c.notLegitimatelyExemptFromAccounting

def CharitableDonationGateByCanon1285 (c : ParishGoodsCase) : Bool :=
  CanonLaw.BookV.Canon1285.charitableDonationGate
    (ParishGoodsDutyByCanon532 c) c.movableGoods c.notStablePatrimony
    c.piousOrCharitablePurpose

def WorkerDutiesByCanon1286 (c : ParishGoodsCase) : Bool :=
  CanonLaw.BookV.Canon1286.justWageDuty (ParishGoodsDutyByCanon532 c)
      c.employsWorkers &&
    CanonLaw.BookV.Canon1286.civilLaborLawDuty
      (ParishGoodsDutyByCanon532 c) c.employsWorkers

def ExtraordinaryActInvalidByCanon1281 (c : ParishGoodsCase) : Bool :=
  CanonLaw.BookV.Canon1281.extraordinaryActInvalidity
    c.exceedsOrdinaryLimits (!c.hasPriorWrittenFaculty)

def CivilLitigationPermissionByCanon1288 (c : ParishGoodsCase) : Bool :=
  CanonLaw.BookV.Canon1288.civilLitigationPermissionGate
    c.publicJuridicPersonLitigation
    c.ordinaryGaveWrittenLitigationPermission

/-- The same identified pastor/administrator has the Book II parish-goods
administration duty and the specified Book V office duties, under explicit
role/title and pre-function facts. Accounting retains its exemption condition. -/
theorem pastor_administrator_duty_set
    (c : ParishGoodsCase)
    (pastor : c.isPastor = true)
    (entrusted : c.entrustedParish = true)
    (title : c.hasLegitimateAdministrationTitle = true)
    (beforeFunction : c.beforeBeginningFunction = true)
    (notExempt : c.notLegitimatelyExemptFromAccounting = true) :
    ParishGoodsDutyByCanon532 c = true ∧
      AdministrationDutyByCanon1282 c = true ∧
      InitialInventoryAndOathDutiesByCanon1283 c = true ∧
      AnnualAdministrationDutiesByCanon1284 c = true ∧
      AnnualAccountingDutyByCanon1287 c = true := by
  simp [ParishGoodsDutyByCanon532,
    CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty,
    AdministrationDutyByCanon1282,
    CanonLaw.BookV.Canon1282.administratorLegalDuty,
    InitialInventoryAndOathDutiesByCanon1283,
    CanonLaw.BookV.Canon1283.priorInventoryDuty,
    CanonLaw.BookV.Canon1283.priorOathDuty,
    CanonLaw.BookV.Canon1283.inventoryPreparationDuty,
    AnnualAdministrationDutiesByCanon1284,
    CanonLaw.BookV.Canon1284.annualReportDuty,
    CanonLaw.BookV.Canon1284.diligentAdministrationDuty,
    AnnualAccountingDutyByCanon1287,
    CanonLaw.BookV.Canon1287.annualAccountingDuty,
    pastor, entrusted, title, beforeFunction, notExempt]

/-- Being responsible for parish administration does not validate an
extraordinary act that lacks the prior written faculty required by the local
c.1281 model. This keeps the office duty and act-validity effect distinct. -/
theorem administration_duty_does_not_validate_extraordinary_act
    (c : ParishGoodsCase)
    (pastor : c.isPastor = true)
    (entrusted : c.entrustedParish = true)
    (exceeds : c.exceedsOrdinaryLimits = true)
    (noFaculty : c.hasPriorWrittenFaculty = false) :
    ParishGoodsDutyByCanon532 c = true ∧
      ExtraordinaryActInvalidByCanon1281 c = true := by
  simp [ParishGoodsDutyByCanon532,
    CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty,
    ExtraordinaryActInvalidByCanon1281,
    CanonLaw.BookV.Canon1281.extraordinaryActInvalidity,
    pastor, entrusted, exceeds, noFaculty]

/-- Administrative duty does not replace the Ordinary's separate written
permission for litigation by a public juridic person. -/
theorem parish_administration_does_not_grant_litigation_permission
    (c : ParishGoodsCase)
    (pastor : c.isPastor = true)
    (entrusted : c.entrustedParish = true)
    (publicLitigation : c.publicJuridicPersonLitigation = true)
    (noPermission : c.ordinaryGaveWrittenLitigationPermission = false) :
    ParishGoodsDutyByCanon532 c = true ∧
      CivilLitigationPermissionByCanon1288 c = false := by
  simp [ParishGoodsDutyByCanon532,
    CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty,
    CivilLitigationPermissionByCanon1288,
    CanonLaw.BookV.Canon1288.civilLitigationPermissionGate,
    pastor, entrusted, publicLitigation, noPermission]

/-- The administration role can support a charitable-gift route only when
the c.1285 property and purpose conditions also hold. -/
theorem parish_duty_composes_with_charitable_gift_conditions
    (c : ParishGoodsCase)
    (pastor : c.isPastor = true)
    (entrusted : c.entrustedParish = true)
    (movable : c.movableGoods = true)
    (notStable : c.notStablePatrimony = true)
    (purpose : c.piousOrCharitablePurpose = true) :
    ParishGoodsDutyByCanon532 c = true ∧
      CharitableDonationGateByCanon1285 c = true := by
  simp [ParishGoodsDutyByCanon532,
    CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty,
    CharitableDonationGateByCanon1285,
    CanonLaw.BookV.Canon1285.charitableDonationGate,
    pastor, entrusted, movable, notStable, purpose]

/-- Administration duty alone does not authorize a charitable donation of
stable patrimony or without the named purpose condition. -/
theorem parish_duty_does_not_authorize_stable_patrimony_gift
    (c : ParishGoodsCase)
    (pastor : c.isPastor = true)
    (entrusted : c.entrustedParish = true)
    (movable : c.movableGoods = true)
    (stable : c.notStablePatrimony = false)
    (purpose : c.piousOrCharitablePurpose = true) :
    ParishGoodsDutyByCanon532 c = true ∧
      CharitableDonationGateByCanon1285 c = false := by
  simp [ParishGoodsDutyByCanon532,
    CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty,
    CharitableDonationGateByCanon1285,
    CanonLaw.BookV.Canon1285.charitableDonationGate,
    pastor, entrusted, movable, stable, purpose]

/-- The same parish-administrator role activates the separate just-wage and
civil-labor-law duties when workers are employed. -/
theorem parish_administration_with_workers_has_labor_duties
    (c : ParishGoodsCase)
    (pastor : c.isPastor = true)
    (entrusted : c.entrustedParish = true)
    (workers : c.employsWorkers = true) :
    ParishGoodsDutyByCanon532 c = true ∧
      WorkerDutiesByCanon1286 c = true := by
  simp [ParishGoodsDutyByCanon532,
    CanonLaw.BookII.Canon532.parishGoodsAdministrationDuty,
    WorkerDutiesByCanon1286, CanonLaw.BookV.Canon1286.justWageDuty,
    CanonLaw.BookV.Canon1286.civilLaborLawDuty, pastor, entrusted,
    workers]

/-- Concrete positive same-pastor administration case. -/
theorem parish_administrator_positive_case :
    let c : ParishGoodsCase := {
      administrator := ⟨"pastor-admin-1"⟩
      parish := ⟨"parish-goods-1"⟩
      act := ⟨"administration-year-1"⟩
      isPastor := true
      entrustedParish := true
      hasLegitimateAdministrationTitle := true
      beforeBeginningFunction := true
      exceedsOrdinaryLimits := false
      hasPriorWrittenFaculty := false
      notLegitimatelyExemptFromAccounting := true
      movableGoods := true
      notStablePatrimony := true
      piousOrCharitablePurpose := true
      employsWorkers := false
      publicJuridicPersonLitigation := false
      ordinaryGaveWrittenLitigationPermission := false
    }
    ParishGoodsDutyByCanon532 c = true ∧
      AdministrationDutyByCanon1282 c = true ∧
      InitialInventoryAndOathDutiesByCanon1283 c = true ∧
      AnnualAdministrationDutiesByCanon1284 c = true ∧
      AnnualAccountingDutyByCanon1287 c = true := by
  decide

end CanonLaw.Stage7.ParishGoodsIntegration
