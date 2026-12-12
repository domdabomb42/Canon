import Std

namespace CanonLaw.BookI.Canon87

/- Canon 87: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary episcopal competence; other restrictions such as c.86 still apply. -/
def bishopMayDispense (diocesanBishop : Bool) (faithful : Bool) (spiritualGood : Bool) (disciplinary : Bool) (supremeAuthority : Bool) (territoryOrSubjects : Bool) (procedural : Bool) (penal : Bool) (speciallyReserved : Bool) : Bool :=
  (diocesanBishop && faithful && spiritualGood && disciplinary && supremeAuthority && territoryOrSubjects && (!(procedural || penal || speciallyReserved)))

/-- Sufficient local test: fixing speciallyReserved = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopMayDispense_blocked (diocesanBishop : Bool) (faithful : Bool) (spiritualGood : Bool) (disciplinary : Bool) (supremeAuthority : Bool) (territoryOrSubjects : Bool) (procedural : Bool) (penal : Bool) :
    bishopMayDispense diocesanBishop faithful spiritualGood disciplinary supremeAuthority territoryOrSubjects procedural penal true = false := by
  cases diocesanBishop <;> cases faithful <;> cases spiritualGood <;> cases disciplinary <;> cases supremeAuthority <;> cases territoryOrSubjects <;> cases procedural <;> cases penal <;> decide

/-- §2: narrow emergency route; qualifying law means same category as §1 apart from Holy See reservation; other reservations and c.291 not overridden. -/
def urgentOrdinaryMayDispense (ordinary : Bool) (qualifyingDisciplinaryLaw : Bool) (difficultRecourse : Bool) (graveHarmDelay : Bool) (seeUsuallyGrants : Bool) (exception291 : Bool) : Bool :=
  (ordinary && qualifyingDisciplinaryLaw && difficultRecourse && graveHarmDelay && seeUsuallyGrants && (!exception291))

/-- Sufficient local test: fixing exception291 = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem urgentOrdinaryMayDispense_blocked (ordinary : Bool) (qualifyingDisciplinaryLaw : Bool) (difficultRecourse : Bool) (graveHarmDelay : Bool) (seeUsuallyGrants : Bool) :
    urgentOrdinaryMayDispense ordinary qualifyingDisciplinaryLaw difficultRecourse graveHarmDelay seeUsuallyGrants true = false := by
  cases ordinary <;> cases qualifyingDisciplinaryLaw <;> cases difficultRecourse <;> cases graveHarmDelay <;> cases seeUsuallyGrants <;> decide

/-- Cross-reference c.86: no episcopal route overrides essential constitution merely by urgency. -/
def constitutiveExclusion (essentiallyConstitutive : Bool) : Bool :=
  essentiallyConstitutive

end CanonLaw.BookI.Canon87
