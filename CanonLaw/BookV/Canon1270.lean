import Std

namespace CanonLaw.BookV.Canon1270

/- Canon 1270: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Specified property of Apostolic See or other public ecclesiastical person; other requirements separate. -/
def specialPrescriptionPeriodGate (holySeeOwner : Bool) (years : Nat) : Bool :=
  ((holySeeOwner && (decide (years ≥ 100))) || ((!holySeeOwner) && (decide (years ≥ 30))))

/-- Explicit owner and property category scope; 197–199 conditions separate. -/
def coveredPropertyPrescriptionGate (coveredProperty : Bool) (holySeeOwner : Bool) (otherPublicEcclesialOwner : Bool) (years : Nat) : Bool :=
  (coveredProperty && ((holySeeOwner && (decide (years ≥ 100))) || (otherPublicEcclesialOwner && (decide (years ≥ 30)))))

end CanonLaw.BookV.Canon1270
