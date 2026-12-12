import Std

namespace CanonLaw.BookVII.Canon1494

/- Canon 1494: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: permissible counterclaim relationship. -/
def counterclaimConnectionGate (connectedToPrincipal : Bool) (removesOrDiminishesClaim : Bool) (notCounterclaimToCounterclaim : Bool) : Bool :=
  (notCounterclaimToCounterclaim && (connectedToPrincipal || removesOrDiminishesClaim))

/-- Sufficient local test: fixing notCounterclaimToCounterclaim = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem counterclaimConnectionGate_blocked (connectedToPrincipal : Bool) (removesOrDiminishesClaim : Bool) :
    counterclaimConnectionGate connectedToPrincipal removesOrDiminishesClaim false = false := by
  cases connectedToPrincipal <;> cases removesOrDiminishesClaim <;> decide

/-- Sufficient local test: fixing removesOrDiminishesClaim = true, notCounterclaimToCounterclaim = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem counterclaimConnectionGate_sufficient (connectedToPrincipal : Bool) :
    counterclaimConnectionGate connectedToPrincipal true true = true := by
  cases connectedToPrincipal <;> decide

/-- p2: Prohibition on counterclaim against a counterclaim. -/
def counterclaimToCounterclaimBar (claimAgainstCounterclaim : Bool) : Bool :=
  claimAgainstCounterclaim

/-- Forum and parties, subject to time rule 1463 and no recursive counterclaim. -/
def counterclaimForumGate (respondentAgainstPetitioner : Bool) (sameJudge : Bool) (sameTrial : Bool) (connectedOrDiminishesClaim : Bool) : Bool :=
  (respondentAgainstPetitioner && sameJudge && sameTrial && connectedOrDiminishesClaim)

/-- Sufficient local test: fixing connectedOrDiminishesClaim = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem counterclaimForumGate_blocked (respondentAgainstPetitioner : Bool) (sameJudge : Bool) (sameTrial : Bool) :
    counterclaimForumGate respondentAgainstPetitioner sameJudge sameTrial false = false := by
  cases respondentAgainstPetitioner <;> cases sameJudge <;> cases sameTrial <;> decide

end CanonLaw.BookVII.Canon1494
