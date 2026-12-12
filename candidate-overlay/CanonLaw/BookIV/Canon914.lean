import Std

namespace CanonLaw.BookIV.Canon914

/- Canon 914: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Prepare for Eucharist with prior sacramental confession. -/
def childPreparationDuty (childHasReason : Bool) (parentsOrPastor : Bool) : Bool :=
  (childHasReason && parentsOrPastor)

/-- Sufficient local test: fixing parentsOrPastor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem childPreparationDuty_blocked (childHasReason : Bool) :
    childPreparationDuty childHasReason false = false := by
  cases childHasReason <;> decide

end CanonLaw.BookIV.Canon914
