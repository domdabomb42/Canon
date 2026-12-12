import Std

namespace CanonLaw.BookII.Canon485

/- Canon 485: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Removal of chancellor/notary by administrator. -/
def administratorRemovalGate (diocesanAdministrator : Bool) (consultorsConsent : Bool) : Bool :=
  (diocesanAdministrator && consultorsConsent)

/-- Sufficient local test: fixing consultorsConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administratorRemovalGate_blocked (diocesanAdministrator : Bool) :
    administratorRemovalGate diocesanAdministrator false = false := by
  cases diocesanAdministrator <;> decide

end CanonLaw.BookII.Canon485
