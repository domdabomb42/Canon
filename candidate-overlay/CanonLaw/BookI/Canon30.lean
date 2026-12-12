import Std

namespace CanonLaw.BookI.Canon30

/- Canon 30: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann29-34_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Exception for executive-only issuer; no general legislative power inferred. -/
def executiveMayLegislate (executiveOnly : Bool) (particularCase : Bool) (competentGrant : Bool) (expressGrant : Bool) (lawful : Bool) (grantConditions : Bool) : Bool :=
  (executiveOnly && particularCase && competentGrant && expressGrant && lawful && grantConditions)

/-- Sufficient local test: fixing grantConditions = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executiveMayLegislate_blocked (executiveOnly : Bool) (particularCase : Bool) (competentGrant : Bool) (expressGrant : Bool) (lawful : Bool) :
    executiveMayLegislate executiveOnly particularCase competentGrant expressGrant lawful false = false := by
  cases executiveOnly <;> cases particularCase <;> cases competentGrant <;> cases expressGrant <;> cases lawful <;> decide

/-- Bar to legislative general decree by executive-only authority outside lawful delegation. -/
def executiveDecreeBar (executiveOnly : Bool) (particularCase : Bool) (competentGrant : Bool) (expressGrant : Bool) (lawful : Bool) (grantConditions : Bool) : Bool :=
  (executiveOnly && (!(particularCase && competentGrant && expressGrant && lawful && grantConditions)))

/-- Sufficient local test: fixing executiveOnly = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executiveDecreeBar_blocked (particularCase : Bool) (competentGrant : Bool) (expressGrant : Bool) (lawful : Bool) (grantConditions : Bool) :
    executiveDecreeBar false particularCase competentGrant expressGrant lawful grantConditions = false := by
  cases particularCase <;> cases competentGrant <;> cases expressGrant <;> cases lawful <;> cases grantConditions <;> decide

/-- Sufficient local test: fixing executiveOnly = true, grantConditions = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executiveDecreeBar_sufficient (particularCase : Bool) (competentGrant : Bool) (expressGrant : Bool) (lawful : Bool) :
    executiveDecreeBar true particularCase competentGrant expressGrant lawful false = true := by
  cases particularCase <;> cases competentGrant <;> cases expressGrant <;> cases lawful <;> decide

end CanonLaw.BookI.Canon30
