import Std

namespace CanonLaw.BookI.Canon134

/- Canon 134: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann129-144_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: local ordinary excludes named institute/society superiors. -/
def localOrdinary (ordinary : Bool) (religiousOrSocietySuperior : Bool) : Bool :=
  (ordinary && (!religiousOrSocietySuperior))

/-- Sufficient local test: fixing religiousOrSocietySuperior = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem localOrdinary_blocked (ordinary : Bool) :
    localOrdinary ordinary true = false := by
  cases ordinary <;> decide

/-- §3: named executive competence gate for bishop, equivalents and specially mandated vicars. -/
def namedBishopCompetence (diocesanBishop : Bool) (equivalent : Bool) (specialMandate : Bool) (vicar : Bool) : Bool :=
  (diocesanBishop || equivalent || (vicar && specialMandate))

/-- Sufficient local test: fixing diocesanBishop = false, equivalent = false, vicar = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem namedBishopCompetence_blocked (specialMandate : Bool) :
    namedBishopCompetence false false specialMandate false = false := by
  cases specialMandate <;> decide

/-- Sufficient local test: fixing equivalent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem namedBishopCompetence_sufficient (diocesanBishop : Bool) (specialMandate : Bool) (vicar : Bool) :
    namedBishopCompetence diocesanBishop true specialMandate vicar = true := by
  cases diocesanBishop <;> cases specialMandate <;> cases vicar <;> decide

/-- §1: ordinary categories, institute/society superiors relative to own members; equivalence and executive power supplied. -/
def ordinaryClassification (pope : Bool) (diocesanBishop : Bool) (equivalentChurchHead : Bool) (generalOrdinaryExecutive : Bool) (majorSuperiorPontificalClerical : Bool) (ownMembers : Bool) (superiorOrdinaryExecutive : Bool) : Bool :=
  (pope || diocesanBishop || equivalentChurchHead || generalOrdinaryExecutive || (majorSuperiorPontificalClerical && ownMembers && superiorOrdinaryExecutive))

/-- Sufficient local test: fixing generalOrdinaryExecutive = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryClassification_sufficient (pope : Bool) (diocesanBishop : Bool) (equivalentChurchHead : Bool) (majorSuperiorPontificalClerical : Bool) (ownMembers : Bool) (superiorOrdinaryExecutive : Bool) :
    ordinaryClassification pope diocesanBishop equivalentChurchHead true majorSuperiorPontificalClerical ownMembers superiorOrdinaryExecutive = true := by
  cases pope <;> cases diocesanBishop <;> cases equivalentChurchHead <;> cases majorSuperiorPontificalClerical <;> cases ownMembers <;> cases superiorOrdinaryExecutive <;> decide

end CanonLaw.BookI.Canon134
