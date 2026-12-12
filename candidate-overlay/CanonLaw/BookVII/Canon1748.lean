import Std

namespace CanonLaw.BookVII.Canon1748

/- Canon 1748: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1732-1752_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Proposal, not completed transfer. -/
def transferProposalGround (usefulCurrentMinistry : Bool) (goodOfSoulsRequires : Bool) (churchNecessityOrAdvantageRequires : Bool) : Bool :=
  (usefulCurrentMinistry && (goodOfSoulsRequires || churchNecessityOrAdvantageRequires))

/-- Sufficient local test: fixing usefulCurrentMinistry = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transferProposalGround_blocked (goodOfSoulsRequires : Bool) (churchNecessityOrAdvantageRequires : Bool) :
    transferProposalGround false goodOfSoulsRequires churchNecessityOrAdvantageRequires = false := by
  cases goodOfSoulsRequires <;> cases churchNecessityOrAdvantageRequires <;> decide

/-- Sufficient local test: fixing usefulCurrentMinistry = true, churchNecessityOrAdvantageRequires = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem transferProposalGround_sufficient (goodOfSoulsRequires : Bool) :
    transferProposalGround true goodOfSoulsRequires true = true := by
  cases goodOfSoulsRequires <;> decide

end CanonLaw.BookVII.Canon1748
