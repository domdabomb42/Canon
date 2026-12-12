import Std

namespace CanonLaw.BookII.Canon707

/- Canon 707: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: residence outside institute permitted. -/
def retiredBishopResidenceGate (retiredReligiousBishop : Bool) (apostolicSeeOtherwise : Bool) : Bool :=
  (retiredReligiousBishop && (!apostolicSeeOtherwise))

/-- Sufficient local test: fixing apostolicSeeOtherwise = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem retiredBishopResidenceGate_blocked (retiredReligiousBishop : Bool) :
    retiredBishopResidenceGate retiredReligiousBishop true = false := by
  cases retiredReligiousBishop <;> decide

/-- [p2] Apply c.402 §2 unless institute elects support; other cases Holy See provision. -/
def emeritusReligiousSupportFormerDiocese (retiredReligiousBishop : Bool) (servedDiocese : Bool) (instituteProvidesSupport : Bool) : Bool :=
  (retiredReligiousBishop && servedDiocese && (!instituteProvidesSupport))

/-- Sufficient local test: fixing instituteProvidesSupport = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem emeritusReligiousSupportFormerDiocese_blocked (retiredReligiousBishop : Bool) (servedDiocese : Bool) :
    emeritusReligiousSupportFormerDiocese retiredReligiousBishop servedDiocese true = false := by
  cases retiredReligiousBishop <;> cases servedDiocese <;> decide

end CanonLaw.BookII.Canon707
