import Std

namespace CanonLaw.BookII.Canon221

/- Canon 221: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: legitimate vindication and defense of rights. -/
def defenseRightGate (faithful : Bool) (possessesRight : Bool) (competentForum : Bool) (accordingToLaw : Bool) : Bool :=
  (faithful && possessesRight && competentForum && accordingToLaw)

/-- Sufficient local test: fixing accordingToLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem defenseRightGate_blocked (faithful : Bool) (possessesRight : Bool) (competentForum : Bool) :
    defenseRightGate faithful possessesRight competentForum false = false := by
  cases faithful <;> cases possessesRight <;> cases competentForum <;> decide

/-- §3: protection against penalties not according to law. -/
def unlawfulPenaltyBar (faithful : Bool) (canonicalPenalty : Bool) (accordingToLaw : Bool) : Bool :=
  (faithful && canonicalPenalty && (!accordingToLaw))

/-- Sufficient local test: fixing accordingToLaw = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unlawfulPenaltyBar_blocked (faithful : Bool) (canonicalPenalty : Bool) :
    unlawfulPenaltyBar faithful canonicalPenalty true = false := by
  cases faithful <;> cases canonicalPenalty <;> decide

/-- §2: right to lawful and equitable adjudication. -/
def equitableTrialRight (faithful : Bool) (summonedByCompetentAuthority : Bool) : Bool :=
  (faithful && summonedByCompetentAuthority)

/-- Sufficient local test: fixing summonedByCompetentAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem equitableTrialRight_blocked (faithful : Bool) :
    equitableTrialRight faithful false = false := by
  cases faithful <;> decide

end CanonLaw.BookII.Canon221
