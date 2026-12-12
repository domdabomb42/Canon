import Std

namespace CanonLaw.BookII.Canon233

/- Canon 233: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: duty on Christian community; heightened duties for specified roles. -/
def vocationFosteringDuty (christianCommunity : Bool) : Bool :=
  christianCommunity

/-- [p1] Teaching and supporting vocations. -/
def bishopVocationPromotionDuty (diocesanBishop : Bool) : Bool :=
  diocesanBishop

/-- [p2] Pastoral support and preparation for mature candidates. -/
def matureVocationAssistanceDuty (priest : Bool) (matureCandidate : Bool) : Bool :=
  (priest && matureCandidate)

/-- Sufficient local test: fixing matureCandidate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem matureVocationAssistanceDuty_blocked (priest : Bool) :
    matureVocationAssistanceDuty priest false = false := by
  cases priest <;> decide

end CanonLaw.BookII.Canon233
