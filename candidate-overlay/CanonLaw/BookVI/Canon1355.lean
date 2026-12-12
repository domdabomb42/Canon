import Std

namespace CanonLaw.BookVI.Canon1355

/- Canon 1355: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2 item 3: remission route. -/
def bishopConfessionRemissionGate (bishop : Bool) (sacramentalConfession : Bool) (undeclaredAutomaticPenaltyByLaw : Bool) (notReserved : Bool) : Bool :=
  (bishop && sacramentalConfession && undeclaredAutomaticPenaltyByLaw && notReserved)

/-- Sufficient local test: fixing notReserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopConfessionRemissionGate_blocked (bishop : Bool) (sacramentalConfession : Bool) (undeclaredAutomaticPenaltyByLaw : Bool) :
    bishopConfessionRemissionGate bishop sacramentalConfession undeclaredAutomaticPenaltyByLaw false = false := by
  cases bishop <;> cases sacramentalConfession <;> cases undeclaredAutomaticPenaltyByLaw <;> decide

/-- Originating ordinary route. -/
def imposedDeclaredLawPenaltyRemissionOrigin (lawPenalty : Bool) (imposedOrDeclared : Bool) (notReserved : Bool) (ordinaryInitiatedOrImposedDeclared : Bool) : Bool :=
  (lawPenalty && imposedOrDeclared && notReserved && ordinaryInitiatedOrImposedDeclared)

/-- Sufficient local test: fixing ordinaryInitiatedOrImposedDeclared = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem imposedDeclaredLawPenaltyRemissionOrigin_blocked (lawPenalty : Bool) (imposedOrDeclared : Bool) (notReserved : Bool) :
    imposedDeclaredLawPenaltyRemissionOrigin lawPenalty imposedOrDeclared notReserved false = false := by
  cases lawPenalty <;> cases imposedOrDeclared <;> cases notReserved <;> decide

/-- Local ordinary with consultation exception. -/
def imposedDeclaredLawPenaltyRemissionLocal (lawPenalty : Bool) (imposedOrDeclared : Bool) (notReserved : Bool) (localOrdinaryOfActualLocation : Bool) (consultedOrigin : Bool) (extraordinaryImpossibility : Bool) : Bool :=
  (lawPenalty && imposedOrDeclared && notReserved && localOrdinaryOfActualLocation && (consultedOrigin || extraordinaryImpossibility))

/-- Sufficient local test: fixing localOrdinaryOfActualLocation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem imposedDeclaredLawPenaltyRemissionLocal_blocked (lawPenalty : Bool) (imposedOrDeclared : Bool) (notReserved : Bool) (consultedOrigin : Bool) (extraordinaryImpossibility : Bool) :
    imposedDeclaredLawPenaltyRemissionLocal lawPenalty imposedOrDeclared notReserved false consultedOrigin extraordinaryImpossibility = false := by
  cases lawPenalty <;> cases imposedOrDeclared <;> cases notReserved <;> cases consultedOrigin <;> cases extraordinaryImpossibility <;> decide

/-- Ordinary in respect of subjects. -/
def undeclaredPenaltySubjectOrdinary (lawPenalty : Bool) (undeclaredAutomatic : Bool) (notReserved : Bool) (subjectOfOrdinary : Bool) : Bool :=
  (lawPenalty && undeclaredAutomatic && notReserved && subjectOfOrdinary)

/-- Sufficient local test: fixing subjectOfOrdinary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem undeclaredPenaltySubjectOrdinary_blocked (lawPenalty : Bool) (undeclaredAutomatic : Bool) (notReserved : Bool) :
    undeclaredPenaltySubjectOrdinary lawPenalty undeclaredAutomatic notReserved false = false := by
  cases lawPenalty <;> cases undeclaredAutomatic <;> cases notReserved <;> decide

/-- Local ordinary territorial routes. -/
def undeclaredPenaltyTerritorialOrdinary (lawPenalty : Bool) (undeclaredAutomatic : Bool) (notReserved : Bool) (actualPresenceInTerritory : Bool) (offenceInTerritory : Bool) : Bool :=
  (lawPenalty && undeclaredAutomatic && notReserved && (actualPresenceInTerritory || offenceInTerritory))

/-- Sufficient local test: fixing notReserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem undeclaredPenaltyTerritorialOrdinary_blocked (lawPenalty : Bool) (undeclaredAutomatic : Bool) (actualPresenceInTerritory : Bool) (offenceInTerritory : Bool) :
    undeclaredPenaltyTerritorialOrdinary lawPenalty undeclaredAutomatic false actualPresenceInTerritory offenceInTerritory = false := by
  cases lawPenalty <;> cases undeclaredAutomatic <;> cases actualPresenceInTerritory <;> cases offenceInTerritory <;> decide

end CanonLaw.BookVI.Canon1355
