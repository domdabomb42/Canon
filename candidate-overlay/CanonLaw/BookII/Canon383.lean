import Std

namespace CanonLaw.BookII.Canon383

/- Canon 383: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: spiritual care of other rites. -/
def riteSpecificCareDuty (diocesanBishop : Bool) (faithfulOfDifferentRite : Bool) : Bool :=
  (diocesanBishop && faithfulOfDifferentRite)

/-- Sufficient local test: fixing faithfulOfDifferentRite = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem riteSpecificCareDuty_blocked (diocesanBishop : Bool) :
    riteSpecificCareDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p1] Residence status, nationality and age not exclusions; extraordinary needs recognized. -/
def allEntrustedPastoralCareDuty (diocesanBishop : Bool) (entrustedFaithful : Bool) : Bool :=
  (diocesanBishop && entrustedFaithful)

/-- Sufficient local test: fixing entrustedFaithful = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem allEntrustedPastoralCareDuty_blocked (diocesanBishop : Bool) :
    allEntrustedPastoralCareDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p3] Courtesy, charity and ecumenism according to Church norms. -/
def ecumenicalCareDuty (diocesanBishop : Bool) (separatedChristians : Bool) : Bool :=
  (diocesanBishop && separatedChristians)

/-- Sufficient local test: fixing separatedChristians = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ecumenicalCareDuty_blocked (diocesanBishop : Bool) :
    ecumenicalCareDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p4] Witness charity; not same canonical membership as baptized. -/
def unbaptizedWitnessDuty (diocesanBishop : Bool) (unbaptizedPersons : Bool) : Bool :=
  (diocesanBishop && unbaptizedPersons)

/-- Sufficient local test: fixing unbaptizedPersons = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unbaptizedWitnessDuty_blocked (diocesanBishop : Bool) :
    unbaptizedWitnessDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon383
