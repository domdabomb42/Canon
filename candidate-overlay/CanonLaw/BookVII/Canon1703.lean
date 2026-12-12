import Std

namespace CanonLaw.BookVII.Canon1703

/- Canon 1703: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: prudent notice to interested party despite no publication. -/
def adverseProofDisclosureDuty (seriousObstacleToPetitionOrDefense : Bool) : Bool :=
  seriousObstacleToPetitionOrDefense

/-- p2: Judge may show requested document or testimony and set observations period. -/
def requestedProofDisclosurePermission (partyRequests : Bool) (documentOrTestimony : Bool) : Bool :=
  (partyRequests && documentOrTestimony)

/-- Sufficient local test: fixing documentOrTestimony = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem requestedProofDisclosurePermission_blocked (partyRequests : Bool) :
    requestedProofDisclosurePermission partyRequests false = false := by
  cases partyRequests <;> decide

/-- No general publication, specific prudent notice retained. -/
def nonconsummationPublicationBar (nonconsummationProcess : Bool) (publicationOfActs : Bool) : Bool :=
  (nonconsummationProcess && publicationOfActs)

/-- Sufficient local test: fixing publicationOfActs = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonconsummationPublicationBar_blocked (nonconsummationProcess : Bool) :
    nonconsummationPublicationBar nonconsummationProcess false = false := by
  cases nonconsummationProcess <;> decide

end CanonLaw.BookVII.Canon1703
