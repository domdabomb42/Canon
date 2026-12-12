import Std

namespace CanonLaw.BookII.Canon294

/- Canon 294: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Competence for personal prelature erection after hearing conferences for specified ends. -/
def erectionGate (apostolicSee : Bool) (conferencesHeard : Bool) (qualifyingPurpose : Bool) : Bool :=
  (apostolicSee && conferencesHeard && qualifyingPurpose)

/-- Sufficient local test: fixing qualifyingPurpose = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem erectionGate_blocked (apostolicSee : Bool) (conferencesHeard : Bool) :
    erectionGate apostolicSee conferencesHeard false = false := by
  cases apostolicSee <;> cases conferencesHeard <;> decide

end CanonLaw.BookII.Canon294
