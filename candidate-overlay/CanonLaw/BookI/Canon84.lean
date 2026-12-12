import Std

namespace CanonLaw.BookI.Canon84

/- Canon 84: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Desert distinct from actual deprivation. -/
def deservesDeprivation (abuse : Bool) : Bool :=
  abuse

/-- Duty following grave abuse and futile warning of own grant. -/
def ordinaryMustDeprive (ordinary : Bool) (ownGrant : Bool) (graveAbuse : Bool) (warningInVain : Bool) : Bool :=
  (ordinary && ownGrant && graveAbuse && warningInVain)

/-- Sufficient local test: fixing warningInVain = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryMustDeprive_blocked (ordinary : Bool) (ownGrant : Bool) (graveAbuse : Bool) :
    ordinaryMustDeprive ordinary ownGrant graveAbuse false = false := by
  cases ordinary <;> cases ownGrant <;> cases graveAbuse <;> decide

/-- Apostolic privilege report under contextual reading of preceding warning/gravity; broader reporting scope remains open. -/
def ordinaryMustNotifySee (ordinary : Bool) (apostolicGrant : Bool) (graveAbuse : Bool) (warningInVain : Bool) : Bool :=
  (ordinary && apostolicGrant && graveAbuse && warningInVain)

/-- Sufficient local test: fixing warningInVain = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryMustNotifySee_blocked (ordinary : Bool) (apostolicGrant : Bool) (graveAbuse : Bool) :
    ordinaryMustNotifySee ordinary apostolicGrant graveAbuse false = false := by
  cases ordinary <;> cases apostolicGrant <;> cases graveAbuse <;> decide

end CanonLaw.BookI.Canon84
