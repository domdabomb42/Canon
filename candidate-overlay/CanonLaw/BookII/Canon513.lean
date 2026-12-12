import Std

namespace CanonLaw.BookII.Canon513

/- Canon 513: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: diocesan pastoral council ceases. -/
def pastoralCouncilCeases (pastoralCouncil : Bool) (seeVacant : Bool) : Bool :=
  (pastoralCouncil && seeVacant)

/-- Sufficient local test: fixing seeVacant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem pastoralCouncilCeases_blocked (pastoralCouncil : Bool) :
    pastoralCouncilCeases pastoralCouncil false = false := by
  cases pastoralCouncil <;> decide

/-- [p1] Term under bishop-issued statutes. -/
def pastoralCouncilTermDuty (diocesanPastoralCouncil : Bool) : Bool :=
  diocesanPastoralCouncil

end CanonLaw.BookII.Canon513
