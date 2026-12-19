import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookI.Canon134
import CanonLaw.BookII.Canon381

/-! Stage 7 Book I/II bridge. Canon 134 named executive competence and
canon 381's local ordinary power remain separate gates for one identified
bishop, jurisdiction, matter and event. The local-jurisdiction facts are
explicit and are never inferred from competence alone. -/
namespace CanonLaw.Stage7.OrdinaryCompetenceIntegration

open CanonLaw.Ontology

structure OrdinaryCompetenceCase where
  bishop : PhysicalPersonId
  jurisdiction : JurisdictionId
  event : EventId
  isDiocesanBishop : Bool
  equivalentBishop : Bool
  speciallyMandatedVicar : Bool
  hasSpecialMandate : Bool
  entrustedDiocese : Bool
  pastoralMatter : Bool
  reservedElsewhere : Bool

def NamedCompetenceByCanon134 (c : OrdinaryCompetenceCase) : Bool :=
  CanonLaw.BookI.Canon134.namedBishopCompetence
    c.isDiocesanBishop c.equivalentBishop c.hasSpecialMandate
    c.speciallyMandatedVicar

def LocalOrdinaryPowerByCanon381 (c : OrdinaryCompetenceCase) : Bool :=
  CanonLaw.BookII.Canon381.ordinaryPowerGate
    c.isDiocesanBishop c.entrustedDiocese c.pastoralMatter c.reservedElsewhere

/-- For the same diocesan bishop and local matter, c.134 competence combines
with c.381's separate jurisdictional and non-reservation conditions. -/
theorem diocesan_competence_and_local_conditions_establish_power
    (c : OrdinaryCompetenceCase)
    (diocesan : c.isDiocesanBishop = true)
    (entrusted : c.entrustedDiocese = true)
    (pastoral : c.pastoralMatter = true)
    (notReserved : c.reservedElsewhere = false) :
    NamedCompetenceByCanon134 c = true ∧
      LocalOrdinaryPowerByCanon381 c = true := by
  constructor
  · simp [NamedCompetenceByCanon134,
      CanonLaw.BookI.Canon134.namedBishopCompetence, diocesan]
  · simp [LocalOrdinaryPowerByCanon381,
      CanonLaw.BookII.Canon381.ordinaryPowerGate, diocesan, entrusted,
      pastoral, notReserved]

/-- A reservation defeats c.381 local power even when c.134 named competence
and the remaining local facts are present. -/
theorem reservation_blocks_local_power_despite_named_competence
    (c : OrdinaryCompetenceCase)
    (diocesan : c.isDiocesanBishop = true)
    (entrusted : c.entrustedDiocese = true)
    (pastoral : c.pastoralMatter = true)
    (reserved : c.reservedElsewhere = true) :
    NamedCompetenceByCanon134 c = true ∧
      LocalOrdinaryPowerByCanon381 c = false := by
  constructor
  · simp [NamedCompetenceByCanon134,
      CanonLaw.BookI.Canon134.namedBishopCompetence, diocesan]
  · simp [LocalOrdinaryPowerByCanon381,
      CanonLaw.BookII.Canon381.ordinaryPowerGate, diocesan, entrusted,
      pastoral, reserved]

/-- Concrete positive joint route with a single bishop and jurisdiction. -/
theorem diocesan_ordinary_positive_case :
    let c : OrdinaryCompetenceCase := {
      bishop := ⟨"bishop-1"⟩
      jurisdiction := ⟨"diocese-1"⟩
      event := ⟨"pastoral-act-1"⟩
      isDiocesanBishop := true
      equivalentBishop := false
      speciallyMandatedVicar := false
      hasSpecialMandate := false
      entrustedDiocese := true
      pastoralMatter := true
      reservedElsewhere := false
    }
    NamedCompetenceByCanon134 c = true ∧
      LocalOrdinaryPowerByCanon381 c = true := by
  decide

end CanonLaw.Stage7.OrdinaryCompetenceIntegration
