import Std

namespace CanonLaw.BookIV.Canon1056

/- Canon 1056: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Unity and indissolubility essential properties. -/
def essentialPropertiesClassification (marriage : Bool) : Bool :=
  marriage

/-- Special firmness of unity and indissolubility by reason of sacrament; no automatic 1141 classification. -/
def sacramentalPropertyFirmness (christianMarriage : Bool) (sacramentalMarriage : Bool) : Bool :=
  (christianMarriage && sacramentalMarriage)

/-- Sufficient local test: fixing sacramentalMarriage = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sacramentalPropertyFirmness_blocked (christianMarriage : Bool) :
    sacramentalPropertyFirmness christianMarriage false = false := by
  cases christianMarriage <;> decide

end CanonLaw.BookIV.Canon1056
