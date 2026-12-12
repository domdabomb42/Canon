import Std

namespace CanonLaw.BookI.Canon31

/- Canon 31: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann29-34_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: power within competence; §2 applies c.8 timing rules. -/
def executoryDecreeAuthorized (executive : Bool) (competent : Bool) (appliesOrUrgesLaw : Bool) : Bool :=
  (executive && competent && appliesOrUrgesLaw)

/-- Sufficient local test: fixing appliesOrUrgesLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem executoryDecreeAuthorized_blocked (executive : Bool) (competent : Bool) :
    executoryDecreeAuthorized executive competent false = false := by
  cases executive <;> cases competent <;> decide

/-- §2: promulgation and vacatio under c.8; see detailed composition module. -/
def canon8TimingRequired (generalExecutoryDecree : Bool) : Bool :=
  generalExecutoryDecree

end CanonLaw.BookI.Canon31
