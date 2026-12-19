import CanonLaw.Core.Acts
import CanonLaw.Core.Identity
import CanonLaw.BookII.Canon262
import CanonLaw.BookIV.Canon985

/-! Stage 7 Book II/IV exception bridge. The seminary rector's default
pastoral route and the resident-confession exception concern the same rector,
seminary, resident, and event. The c.985 exception is represented directly in
the c.262 exclusion input; the two effects are not collapsed. -/
namespace CanonLaw.Stage7.SeminaryConfessionIntegration

open CanonLaw.Ontology

structure SeminaryConfessionCase where
  rector : PhysicalPersonId
  seminary : JuridicPersonId
  resident : PhysicalPersonId
  event : EventId
  inSeminary : Bool
  rectorOrDelegate : Bool
  matrimonialMatter : Bool
  freelyRequested : Bool
  particularCase : Bool

def ResidentConfessionExceptionByCanon985 (c : SeminaryConfessionCase) : Bool :=
  CanonLaw.BookIV.Canon985.residentConfessionException
    c.freelyRequested c.particularCase

def RectorPastorRouteByCanon262 (c : SeminaryConfessionCase) : Bool :=
  CanonLaw.BookII.Canon262.rectorPastorGate
    c.inSeminary c.rectorOrDelegate c.matrimonialMatter
    (ResidentConfessionExceptionByCanon985 c)

/-- When the c.985 resident-confession exception applies to the same case,
the c.262 rector-pastor route is excluded, even when the other local route
conditions hold. -/
theorem resident_confession_exception_excludes_rector_route
    (c : SeminaryConfessionCase)
    (inSeminary : c.inSeminary = true)
    (rector : c.rectorOrDelegate = true)
    (notMarriage : c.matrimonialMatter = false)
    (requested : c.freelyRequested = true)
    (particular : c.particularCase = true) :
    ResidentConfessionExceptionByCanon985 c = true ∧
      RectorPastorRouteByCanon262 c = false := by
  constructor
  · simp [ResidentConfessionExceptionByCanon985,
      CanonLaw.BookIV.Canon985.residentConfessionException, requested,
      particular]
  · simp [RectorPastorRouteByCanon262,
      CanonLaw.BookII.Canon262.rectorPastorGate,
      ResidentConfessionExceptionByCanon985,
      CanonLaw.BookIV.Canon985.residentConfessionException, inSeminary,
      rector, notMarriage, requested, particular]

/-- The ordinary seminary pastoral route remains available outside marriage
when the c.985 exception's facts do not both hold. -/
theorem rector_route_when_exception_conditions_fail
    (c : SeminaryConfessionCase)
    (inSeminary : c.inSeminary = true)
    (rector : c.rectorOrDelegate = true)
    (notMarriage : c.matrimonialMatter = false)
    (notException : ResidentConfessionExceptionByCanon985 c = false) :
    RectorPastorRouteByCanon262 c = true := by
  simp [RectorPastorRouteByCanon262,
    CanonLaw.BookII.Canon262.rectorPastorGate, inSeminary, rector,
    notMarriage, notException]

/-- Concrete exception case for one resident and confession event. -/
theorem resident_exception_counterexample :
    let c : SeminaryConfessionCase := {
      rector := ⟨"rector-1"⟩
      seminary := ⟨"seminary-1"⟩
      resident := ⟨"resident-1"⟩
      event := ⟨"confession-event-2"⟩
      inSeminary := true
      rectorOrDelegate := true
      matrimonialMatter := false
      freelyRequested := true
      particularCase := true
    }
    ResidentConfessionExceptionByCanon985 c = true ∧
      RectorPastorRouteByCanon262 c = false := by
  decide

end CanonLaw.Stage7.SeminaryConfessionIntegration
