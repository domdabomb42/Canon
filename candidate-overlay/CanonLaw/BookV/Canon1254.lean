import Std

namespace CanonLaw.BookV.Canon1254

/- Canon 1254: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: innate right over temporal goods for proper ends. -/
def churchTemporalGoodsRight (ecclesialPurpose : Bool) : Bool :=
  ecclesialPurpose

/-- §1: ecclesial property competence independent of civil power; civil-law effects distinct. -/
def temporalGoodsRight (catholicChurch : Bool) (properPurpose : Bool) : Bool :=
  (catholicChurch && properPurpose)

/-- Sufficient local test: fixing properPurpose = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem temporalGoodsRight_blocked (catholicChurch : Bool) :
    temporalGoodsRight catholicChurch false = false := by
  cases catholicChurch <;> decide

/-- §2: listed principal purposes, not exhaustive. -/
def principalPurposeClassification (worship : Bool) (ministersSupport : Bool) (apostolateOrCharity : Bool) : Bool :=
  (worship || ministersSupport || apostolateOrCharity)

/-- Sufficient local test: fixing apostolateOrCharity = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem principalPurposeClassification_sufficient (worship : Bool) (ministersSupport : Bool) :
    principalPurposeClassification worship ministersSupport true = true := by
  cases worship <;> cases ministersSupport <;> decide

end CanonLaw.BookV.Canon1254
