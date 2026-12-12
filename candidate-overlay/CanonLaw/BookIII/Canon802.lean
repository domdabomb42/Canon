import Std

namespace CanonLaw.BookIII.Canon802

/- Canon 802: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann793-821_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: provision obligation. -/
def schoolEstablishmentDuty (diocesanBishop : Bool) (christianSpiritSchoolsUnavailable : Bool) : Bool :=
  (diocesanBishop && christianSpiritSchoolsUnavailable)

/-- Sufficient local test: fixing christianSpiritSchoolsUnavailable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem schoolEstablishmentDuty_blocked (diocesanBishop : Bool) :
    schoolEstablishmentDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p2] Provide vocational, technical and other schools for special needs where expedient. -/
def specialSchoolProvisionDuty (diocesanBishop : Bool) (expedient : Bool) : Bool :=
  (diocesanBishop && expedient)

/-- Sufficient local test: fixing expedient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem specialSchoolProvisionDuty_blocked (diocesanBishop : Bool) :
    specialSchoolProvisionDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookIII.Canon802
