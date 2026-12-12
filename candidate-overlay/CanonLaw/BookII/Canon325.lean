import Std

namespace CanonLaw.BookII.Canon325

/- Canon 325: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: free administration subject to competent vigilance; pious gifts special rule. -/
def goodsAdministrationGate (privateAssociation : Bool) (accordingToStatutes : Bool) : Bool :=
  (privateAssociation && accordingToStatutes)

/-- Sufficient local test: fixing accordingToStatutes = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem goodsAdministrationGate_blocked (privateAssociation : Bool) :
    goodsAdministrationGate privateAssociation false = false := by
  cases privateAssociation <;> decide

/-- [p2] Special c.1301 oversight. -/
def piousGoodsOrdinaryOversight (privateAssociation : Bool) (piousDonationOrLegacy : Bool) : Bool :=
  (privateAssociation && piousDonationOrLegacy)

/-- Sufficient local test: fixing piousDonationOrLegacy = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem piousGoodsOrdinaryOversight_blocked (privateAssociation : Bool) :
    piousGoodsOrdinaryOversight privateAssociation false = false := by
  cases privateAssociation <;> decide

end CanonLaw.BookII.Canon325
