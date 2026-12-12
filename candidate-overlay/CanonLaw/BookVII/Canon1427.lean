import Std

namespace CanonLaw.BookVII.Canon1427

/- Canon 1427: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: diocesan forum. -/
def diocesanFirstInstanceReligiousDispute (differentInstitutes : Bool) (sameDiocesanClericalInstitute : Bool) (sameLayInstitute : Bool) (religiousVersusNonReligious : Bool) : Bool :=
  (differentInstitutes || sameDiocesanClericalInstitute || sameLayInstitute || religiousVersusNonReligious)

/-- Sufficient local test: fixing religiousVersusNonReligious = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanFirstInstanceReligiousDispute_sufficient (differentInstitutes : Bool) (sameDiocesanClericalInstitute : Bool) (sameLayInstitute : Bool) :
    diocesanFirstInstanceReligiousDispute differentInstitutes sameDiocesanClericalInstitute sameLayInstitute true = true := by
  cases differentInstitutes <;> cases sameDiocesanClericalInstitute <;> cases sameLayInstitute <;> decide

/-- p1: Provincial superior normally; autonomous monastery local abbot. -/
def samePontificalInstituteForum (sameClericalPontificalInstitute : Bool) (constitutionsOtherwise : Bool) : Bool :=
  (sameClericalPontificalInstitute && (!constitutionsOtherwise))

/-- Sufficient local test: fixing constitutionsOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem samePontificalInstituteForum_blocked (sameClericalPontificalInstitute : Bool) :
    samePontificalInstituteForum sameClericalPontificalInstitute true = false := by
  cases sameClericalPontificalInstitute <;> decide

/-- p2: Supreme moderator personally or delegate; separate monastery route. -/
def interProvinceForum (twoProvincesOfInstitute : Bool) (constitutionsOtherwise : Bool) : Bool :=
  (twoProvincesOfInstitute && (!constitutionsOtherwise))

/-- Sufficient local test: fixing constitutionsOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interProvinceForum_blocked (twoProvincesOfInstitute : Bool) :
    interProvinceForum twoProvincesOfInstitute true = false := by
  cases twoProvincesOfInstitute <;> decide

/-- p2: Congregation abbot superior forum. -/
def interMonasteryForum (twoMonasteries : Bool) (constitutionsOtherwise : Bool) : Bool :=
  (twoMonasteries && (!constitutionsOtherwise))

/-- Sufficient local test: fixing constitutionsOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem interMonasteryForum_blocked (twoMonasteries : Bool) :
    interMonasteryForum twoMonasteries true = false := by
  cases twoMonasteries <;> decide

end CanonLaw.BookVII.Canon1427
