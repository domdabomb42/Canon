import Std

namespace CanonLaw.BookI.Canon173

/- Canon 173: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: minimum two tellers from group. -/
def tellerMinimum (tellers : Nat) : Bool :=
  (decide (tellers ≥ 2))

/-- §3: voting without effect when ballots exceed electors. -/
def ballotExcess (votes : Nat) (electors : Nat) : Bool :=
  (decide (votes > electors))

/-- §2: collect, compare ballot count in chair's presence, count and announce totals. -/
def tellerCountingDuties (electionTeller : Bool) : Bool :=
  electionTeller

/-- §4: accurate record, signatures of secretary/chair/tellers and archive preservation. -/
def electionRecordDuty (electionHeld : Bool) : Bool :=
  electionHeld

end CanonLaw.BookI.Canon173
