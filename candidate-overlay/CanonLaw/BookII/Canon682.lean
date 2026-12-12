import Std

namespace CanonLaw.BookII.Canon682

/- Canon 682: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: appointment gate. -/
def religiousOfficeAppointmentGate (diocesanBishop : Bool) (religiousCandidate : Bool) (superiorPresentation : Bool) (superiorAssent : Bool) : Bool :=
  (diocesanBishop && religiousCandidate && (superiorPresentation || superiorAssent))

/-- Sufficient local test: fixing religiousCandidate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousOfficeAppointmentGate_blocked (diocesanBishop : Bool) (superiorPresentation : Bool) (superiorAssent : Bool) :
    religiousOfficeAppointmentGate diocesanBishop false superiorPresentation superiorAssent = false := by
  cases diocesanBishop <;> cases superiorPresentation <;> cases superiorAssent <;> decide

/-- Sufficient local test: fixing diocesanBishop = true, religiousCandidate = true, superiorAssent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousOfficeAppointmentGate_sufficient (superiorPresentation : Bool) :
    religiousOfficeAppointmentGate true true superiorPresentation true = true := by
  cases superiorPresentation <;> decide

/-- §2: two routes, no mutual consent requirement. -/
def removalGate (religiousOffice : Bool) (entrustingAuthority : Bool) (superiorInformed : Bool) (religiousSuperior : Bool) (entrustingAuthorityInformed : Bool) : Bool :=
  (religiousOffice && ((entrustingAuthority && superiorInformed) || (religiousSuperior && entrustingAuthorityInformed)))

/-- Sufficient local test: fixing religiousOffice = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem removalGate_blocked (entrustingAuthority : Bool) (superiorInformed : Bool) (religiousSuperior : Bool) (entrustingAuthorityInformed : Bool) :
    removalGate false entrustingAuthority superiorInformed religiousSuperior entrustingAuthorityInformed = false := by
  cases entrustingAuthority <;> cases superiorInformed <;> cases religiousSuperior <;> cases entrustingAuthorityInformed <;> decide

/-- Sufficient local test: fixing religiousOffice = true, religiousSuperior = true, entrustingAuthorityInformed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem removalGate_sufficient (entrustingAuthority : Bool) (superiorInformed : Bool) :
    removalGate true entrustingAuthority superiorInformed true true = true := by
  cases entrustingAuthority <;> cases superiorInformed <;> decide

end CanonLaw.BookII.Canon682
