import Std

namespace CanonLaw.BookVII.Canon1442

/- Canon 1442: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Supreme judge. -/
def supremeJudicialAuthority (romanPontiff : Bool) : Bool :=
  romanPontiff

/-- Personal, ordinary or delegated judgment. -/
def papalJudicialRoute (romanPontiff : Bool) (personal : Bool) (ordinaryApostolicTribunal : Bool) (delegatedJudge : Bool) : Bool :=
  (romanPontiff && (personal || ordinaryApostolicTribunal || delegatedJudge))

/-- Sufficient local test: fixing romanPontiff = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem papalJudicialRoute_blocked (personal : Bool) (ordinaryApostolicTribunal : Bool) (delegatedJudge : Bool) :
    papalJudicialRoute false personal ordinaryApostolicTribunal delegatedJudge = false := by
  cases personal <;> cases ordinaryApostolicTribunal <;> cases delegatedJudge <;> decide

/-- Sufficient local test: fixing romanPontiff = true, delegatedJudge = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem papalJudicialRoute_sufficient (personal : Bool) (ordinaryApostolicTribunal : Bool) :
    papalJudicialRoute true personal ordinaryApostolicTribunal true = true := by
  cases personal <;> cases ordinaryApostolicTribunal <;> decide

end CanonLaw.BookVII.Canon1442
