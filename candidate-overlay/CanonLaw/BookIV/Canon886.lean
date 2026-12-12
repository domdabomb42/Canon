import Std

namespace CanonLaw.BookIV.Canon886

/- Canon 886: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann879-958_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: liceity for external subjects in own diocese. -/
def ownDioceseExternalGate (bishop : Bool) (ownDiocese : Bool) (notExpressProhibition : Bool) : Bool :=
  (bishop && ownDiocese && notExpressProhibition)

/-- Sufficient local test: fixing notExpressProhibition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ownDioceseExternalGate_blocked (bishop : Bool) (ownDiocese : Bool) :
    ownDioceseExternalGate bishop ownDiocese false = false := by
  cases bishop <;> cases ownDiocese <;> decide

/-- p2: Territorial liceity, distinct from power of orders. -/
def otherDioceseBishopLiceityGate (bishop : Bool) (otherDiocese : Bool) (ownSubject : Bool) (permissionAtLeastPresumed : Bool) : Bool :=
  (bishop && otherDiocese && (ownSubject || permissionAtLeastPresumed))

/-- Sufficient local test: fixing otherDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherDioceseBishopLiceityGate_blocked (bishop : Bool) (ownSubject : Bool) (permissionAtLeastPresumed : Bool) :
    otherDioceseBishopLiceityGate bishop false ownSubject permissionAtLeastPresumed = false := by
  cases bishop <;> cases ownSubject <;> cases permissionAtLeastPresumed <;> decide

/-- Sufficient local test: fixing bishop = true, otherDiocese = true, permissionAtLeastPresumed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherDioceseBishopLiceityGate_sufficient (ownSubject : Bool) :
    otherDioceseBishopLiceityGate true true ownSubject true = true := by
  cases ownSubject <;> decide

end CanonLaw.BookIV.Canon886
