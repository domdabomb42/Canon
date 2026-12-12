import Std

namespace CanonLaw.BookVI.Canon1376

/- Canon 1376: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1364-1399_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 item 2: statutory offence ground; liability separately established. -/
def goodsAdministrationOffenceGround (ecclesiasticalGoods : Bool) (alienationOrAdministration : Bool) (missingRequiredFormalities : Bool) : Bool :=
  (ecclesiasticalGoods && alienationOrAdministration && missingRequiredFormalities)

/-- Sufficient local test: fixing missingRequiredFormalities = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem goodsAdministrationOffenceGround_blocked (ecclesiasticalGoods : Bool) (alienationOrAdministration : Bool) :
    goodsAdministrationOffenceGround ecclesiasticalGoods alienationOrAdministration false = false := by
  cases ecclesiasticalGoods <;> cases alienationOrAdministration <;> decide

/-- Listed sanctions; repair obligation preserved. -/
def goodsTheftOrRevenueObstructionGround (stealsEcclesiasticalGoods : Bool) (preventsReceiptOfProceeds : Bool) : Bool :=
  (stealsEcclesiasticalGoods || preventsReceiptOfProceeds)

/-- Sufficient local test: fixing preventsReceiptOfProceeds = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem goodsTheftOrRevenueObstructionGround_sufficient (stealsEcclesiasticalGoods : Bool) :
    goodsTheftOrRevenueObstructionGround stealsEcclesiasticalGoods true = true := by
  cases stealsEcclesiasticalGoods <;> decide

/-- Sanction even for grave negligence; deprivation possible. -/
def graveCulpabilityAdministrationGround (offence1376p1i2 : Bool) (gravePersonalCulpability : Bool) : Bool :=
  (offence1376p1i2 && gravePersonalCulpability)

/-- Sufficient local test: fixing gravePersonalCulpability = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem graveCulpabilityAdministrationGround_blocked (offence1376p1i2 : Bool) :
    graveCulpabilityAdministrationGround offence1376p1i2 false = false := by
  cases offence1376p1i2 <;> decide

/-- Distinct negligent administration ground. -/
def otherGraveAdministrationNegligenceGround (administersEcclesiasticalGoods : Bool) (otherwiseGravelyNegligent : Bool) : Bool :=
  (administersEcclesiasticalGoods && otherwiseGravelyNegligent)

/-- Sufficient local test: fixing otherwiseGravelyNegligent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherGraveAdministrationNegligenceGround_blocked (administersEcclesiasticalGoods : Bool) :
    otherGraveAdministrationNegligenceGround administersEcclesiasticalGoods false = false := by
  cases administersEcclesiasticalGoods <;> decide

end CanonLaw.BookVI.Canon1376
