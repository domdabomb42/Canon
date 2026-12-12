import Std

namespace CanonLaw.BookII.Canon647

/- Canon 647: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: exception to designated house. -/
def alternativeNovitiateGate (otherInstituteHouse : Bool) (supremeModeratorGrant : Bool) (councilConsent : Bool) (approvedDirector : Bool) : Bool :=
  (otherInstituteHouse && supremeModeratorGrant && councilConsent && approvedDirector)

/-- Sufficient local test: fixing approvedDirector = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem alternativeNovitiateGate_blocked (otherInstituteHouse : Bool) (supremeModeratorGrant : Bool) (councilConsent : Bool) :
    alternativeNovitiateGate otherInstituteHouse supremeModeratorGrant councilConsent false = false := by
  cases otherInstituteHouse <;> cases supremeModeratorGrant <;> cases councilConsent <;> decide

/-- [p1] Erection, transfer and suppression of novitiate house. -/
def novitiateHouseChangeGate (supremeModerator : Bool) (writtenDecree : Bool) (councilConsent : Bool) : Bool :=
  (supremeModerator && writtenDecree && councilConsent)

/-- Sufficient local test: fixing councilConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem novitiateHouseChangeGate_blocked (supremeModerator : Bool) (writtenDecree : Bool) :
    novitiateHouseChangeGate supremeModerator writtenDecree false = false := by
  cases supremeModerator <;> cases writtenDecree <;> decide

/-- [p3] Group temporary residence distinct from individual alternative. -/
def novitiateGroupResidenceGate (majorSuperior : Bool) (designatedOtherInstituteHouse : Bool) (limitedPeriod : Bool) : Bool :=
  (majorSuperior && designatedOtherInstituteHouse && limitedPeriod)

/-- Sufficient local test: fixing limitedPeriod = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem novitiateGroupResidenceGate_blocked (majorSuperior : Bool) (designatedOtherInstituteHouse : Bool) :
    novitiateGroupResidenceGate majorSuperior designatedOtherInstituteHouse false = false := by
  cases majorSuperior <;> cases designatedOtherInstituteHouse <;> decide

end CanonLaw.BookII.Canon647
