import Std

namespace CanonLaw.BookII.Canon212

/- Canon 212: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: conditions for manifesting opinions; possible duty separately adjudicated. -/
def opinionRightGate (faithful : Bool) (appropriateCompetence : Bool) (churchGood : Bool) (faithMoralsReverence : Bool) (dignityAndCommonGood : Bool) : Bool :=
  (faithful && appropriateCompetence && churchGood && faithMoralsReverence && dignityAndCommonGood)

/-- Sufficient local test: fixing dignityAndCommonGood = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem opinionRightGate_blocked (faithful : Bool) (appropriateCompetence : Bool) (churchGood : Bool) (faithMoralsReverence : Bool) :
    opinionRightGate faithful appropriateCompetence churchGood faithMoralsReverence false = false := by
  cases faithful <;> cases appropriateCompetence <;> cases churchGood <;> cases faithMoralsReverence <;> decide

/-- §1: role and act qualification necessary; interaction with higher law separately adjudicated. -/
def pastoralObedienceDuty (faithful : Bool) (pastorRepresentsChrist : Bool) (teachingFaithOrGoverning : Bool) : Bool :=
  (faithful && pastorRepresentsChrist && teachingFaithOrGoverning)

/-- Sufficient local test: fixing teachingFaithOrGoverning = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastoralObedienceDuty_blocked (faithful : Bool) (pastorRepresentsChrist : Bool) :
    pastoralObedienceDuty faithful pastorRepresentsChrist false = false := by
  cases faithful <;> cases pastorRepresentsChrist <;> decide

/-- §2: distinct freedom to communicate needs or wishes. -/
def needsCommunicationRight (faithful : Bool) (communicatesNeedsOrDesires : Bool) (toPastors : Bool) : Bool :=
  (faithful && communicatesNeedsOrDesires && toPastors)

/-- Sufficient local test: fixing toPastors = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem needsCommunicationRight_blocked (faithful : Bool) (communicatesNeedsOrDesires : Bool) :
    needsCommunicationRight faithful communicatesNeedsOrDesires false = false := by
  cases faithful <;> cases communicatesNeedsOrDesires <;> decide

/-- §3: circumstances of duty supplied; not all permissible expressions obligatory. -/
def opinionDutyGate (faithful : Bool) (appropriateCompetence : Bool) (churchGood : Bool) (faithMoralsReverence : Bool) (dignityAndCommonGood : Bool) (circumstancesRequire : Bool) : Bool :=
  (faithful && appropriateCompetence && churchGood && faithMoralsReverence && dignityAndCommonGood && circumstancesRequire)

/-- Sufficient local test: fixing circumstancesRequire = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem opinionDutyGate_blocked (faithful : Bool) (appropriateCompetence : Bool) (churchGood : Bool) (faithMoralsReverence : Bool) (dignityAndCommonGood : Bool) :
    opinionDutyGate faithful appropriateCompetence churchGood faithMoralsReverence dignityAndCommonGood false = false := by
  cases faithful <;> cases appropriateCompetence <;> cases churchGood <;> cases faithMoralsReverence <;> cases dignityAndCommonGood <;> decide

end CanonLaw.BookII.Canon212
