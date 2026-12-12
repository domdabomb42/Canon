import Std

namespace CanonLaw.BookII.Canon381

/- Canon 381: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: local ordinary jurisdiction. -/
def ordinaryPowerGate (diocesanBishop : Bool) (entrustedDiocese : Bool) (pastoralMatter : Bool) (reservedElsewhere : Bool) : Bool :=
  (diocesanBishop && entrustedDiocese && pastoralMatter && (!reservedElsewhere))

/-- Sufficient local test: fixing reservedElsewhere = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryPowerGate_blocked (diocesanBishop : Bool) (entrustedDiocese : Bool) (pastoralMatter : Bool) :
    ordinaryPowerGate diocesanBishop entrustedDiocese pastoralMatter true = false := by
  cases diocesanBishop <;> cases entrustedDiocese <;> cases pastoralMatter <;> decide

/-- [p2] Legal equivalence conditional, not episcopal sacramental character. -/
def equivalentBishopAuthorityGate (governsCommunityUnder368 : Bool) (lawOrNatureOtherwise : Bool) : Bool :=
  (governsCommunityUnder368 && (!lawOrNatureOtherwise))

/-- Sufficient local test: fixing lawOrNatureOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem equivalentBishopAuthorityGate_blocked (governsCommunityUnder368 : Bool) :
    equivalentBishopAuthorityGate governsCommunityUnder368 true = false := by
  cases governsCommunityUnder368 <;> decide

end CanonLaw.BookII.Canon381
