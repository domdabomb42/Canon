import Std

namespace CanonLaw.BookIV.Canon1174

/- Canon 1174: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1166-1190_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: obligation according to constitutions. -/
def constitutionsHoursDuty (instituteOrSocietyMember : Bool) (constitutionRequires : Bool) : Bool :=
  (instituteOrSocietyMember && constitutionRequires)

/-- Sufficient local test: fixing constitutionRequires = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem constitutionsHoursDuty_blocked (instituteOrSocietyMember : Bool) :
    constitutionsHoursDuty instituteOrSocietyMember false = false := by
  cases instituteOrSocietyMember <;> decide

/-- p1: Subject to canon 276 norms; no quantification of exact hours here. -/
def clericHoursDuty (cleric : Bool) : Bool :=
  cleric

/-- p2: Invitation, not binding clerical obligation. -/
def layHoursInvitation (otherFaithful : Bool) (circumstancesPermit : Bool) : Bool :=
  (otherFaithful && circumstancesPermit)

/-- Sufficient local test: fixing circumstancesPermit = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem layHoursInvitation_blocked (otherFaithful : Bool) :
    layHoursInvitation otherFaithful false = false := by
  cases otherFaithful <;> decide

end CanonLaw.BookIV.Canon1174
