import Std

namespace CanonLaw.BookIV.Canon1190

/- Canon 1190: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: permission for valid alienation/transfer. -/
def relicAlienationValidityGate (significantOrHighlyVenerated : Bool) (relicTransferredPermanentlyOrAlienated : Bool) (apostolicPermission : Bool) : Bool :=
  ((!(significantOrHighlyVenerated && relicTransferredPermanentlyOrAlienated)) || apostolicPermission)

/-- Sufficient local test: fixing apostolicPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem relicAlienationValidityGate_sufficient (significantOrHighlyVenerated : Bool) (relicTransferredPermanentlyOrAlienated : Bool) :
    relicAlienationValidityGate significantOrHighlyVenerated relicTransferredPermanentlyOrAlienated true = true := by
  cases significantOrHighlyVenerated <;> cases relicTransferredPermanentlyOrAlienated <;> decide

/-- p1: Prohibition distinct from validity of transfer. -/
def relicSaleProhibition (sacredRelic : Bool) (sale : Bool) : Bool :=
  (sacredRelic && sale)

/-- Sufficient local test: fixing sale = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem relicSaleProhibition_blocked (sacredRelic : Bool) :
    relicSaleProhibition sacredRelic false = false := by
  cases sacredRelic <;> decide

/-- p3: Extends paragraph 2 to venerated images. -/
def veneratedImageTransferValidityBar (imageGreatlyVenerated : Bool) (alienationOrPermanentTransfer : Bool) (apostolicPermission : Bool) : Bool :=
  (imageGreatlyVenerated && alienationOrPermanentTransfer && (!apostolicPermission))

/-- Sufficient local test: fixing apostolicPermission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem veneratedImageTransferValidityBar_blocked (imageGreatlyVenerated : Bool) (alienationOrPermanentTransfer : Bool) :
    veneratedImageTransferValidityBar imageGreatlyVenerated alienationOrPermanentTransfer true = false := by
  cases imageGreatlyVenerated <;> cases alienationOrPermanentTransfer <;> decide

end CanonLaw.BookIV.Canon1190
