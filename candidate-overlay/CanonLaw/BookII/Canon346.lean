import Std

namespace CanonLaw.BookII.Canon346

/- Canon 346: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: historical statutory composition fragment; special legislation requires review. -/
def ordinaryAssemblyElectedMajority (conferenceElectedBishops : Nat) (total : Nat) : Bool :=
  ((decide (conferenceElectedBishops ≤ total)) && (decide ((2 * conferenceElectedBishops) > total)))

/-- [p2] Special law classifies composition; urgency is not a voting threshold. -/
def extraordinaryAssemblyCompositionGate (extraordinaryGeneralSession : Bool) (majorityByOffice : Bool) (remainderAppointedAsRequired : Bool) (religiousMembersAsRequired : Bool) : Bool :=
  (extraordinaryGeneralSession && majorityByOffice && remainderAppointedAsRequired && religiousMembersAsRequired)

/-- Sufficient local test: fixing religiousMembersAsRequired = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem extraordinaryAssemblyCompositionGate_blocked (extraordinaryGeneralSession : Bool) (majorityByOffice : Bool) (remainderAppointedAsRequired : Bool) :
    extraordinaryAssemblyCompositionGate extraordinaryGeneralSession majorityByOffice remainderAppointedAsRequired false = false := by
  cases extraordinaryGeneralSession <;> cases majorityByOffice <;> cases remainderAppointedAsRequired <;> decide

/-- [p3] Regional composition under special law. -/
def specialAssemblyRegionGate (specialSession : Bool) (membersFromConcernedRegions : Bool) (specialLawObserved : Bool) : Bool :=
  (specialSession && membersFromConcernedRegions && specialLawObserved)

/-- Sufficient local test: fixing specialLawObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specialAssemblyRegionGate_blocked (specialSession : Bool) (membersFromConcernedRegions : Bool) :
    specialAssemblyRegionGate specialSession membersFromConcernedRegions false = false := by
  cases specialSession <;> cases membersFromConcernedRegions <;> decide

end CanonLaw.BookII.Canon346
