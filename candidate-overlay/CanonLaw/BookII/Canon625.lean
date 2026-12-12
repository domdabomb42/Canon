import Std

namespace CanonLaw.BookII.Canon625

/- Canon 625: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: confirmation required for elected route. -/
def otherSuperiorElectionGate (otherSuperior : Bool) (elected : Bool) (competentMajorSuperiorConfirmation : Bool) : Bool :=
  (otherSuperior && elected && competentMajorSuperiorConfirmation)

/-- Sufficient local test: fixing competentMajorSuperiorConfirmation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherSuperiorElectionGate_blocked (otherSuperior : Bool) (elected : Bool) :
    otherSuperiorElectionGate otherSuperior elected false = false := by
  cases otherSuperior <;> cases elected <;> decide

/-- [p1] Supreme moderator designated by canonical election. -/
def supremeModeratorDesignationGate (canonicalElection : Bool) (constitutionsObserved : Bool) : Bool :=
  (canonicalElection && constitutionsObserved)

/-- Sufficient local test: fixing constitutionsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem supremeModeratorDesignationGate_blocked (canonicalElection : Bool) :
    supremeModeratorDesignationGate canonicalElection false = false := by
  cases canonicalElection <;> decide

/-- [p2] Principal see bishop presides at specified elections. -/
def principalSeeBishopPresides (principalSeeBishop : Bool) (election615OrDiocesanSupremeModerator : Bool) : Bool :=
  (principalSeeBishop && election615OrDiocesanSupremeModerator)

/-- Sufficient local test: fixing election615OrDiocesanSupremeModerator = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem principalSeeBishopPresides_blocked (principalSeeBishop : Bool) :
    principalSeeBishopPresides principalSeeBishop false = false := by
  cases principalSeeBishop <;> decide

end CanonLaw.BookII.Canon625
