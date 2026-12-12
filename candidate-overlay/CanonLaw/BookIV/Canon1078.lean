import Std

namespace CanonLaw.BookIV.Canon1078

/- Canon 1078: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: no dispensation from these impediments. -/
def nonDispensableConsanguinity (directLine : Bool) (collateralSecondDegree : Bool) : Bool :=
  (directLine || collateralSecondDegree)

/-- Sufficient local test: fixing collateralSecondDegree = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonDispensableConsanguinity_sufficient (directLine : Bool) :
    nonDispensableConsanguinity directLine true = true := by
  cases directLine <;> decide

/-- §1: ordinary competence with exclusions. -/
def ordinaryImpedimentDispensationGate (ordinary : Bool) (subjectOrPresent : Bool) (ecclesiasticalImpediment : Bool) (notReserved : Bool) (notNonDispensable : Bool) : Bool :=
  (ordinary && subjectOrPresent && ecclesiasticalImpediment && notReserved && notNonDispensable)

/-- Sufficient local test: fixing notNonDispensable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryImpedimentDispensationGate_blocked (ordinary : Bool) (subjectOrPresent : Bool) (ecclesiasticalImpediment : Bool) (notReserved : Bool) :
    ordinaryImpedimentDispensationGate ordinary subjectOrPresent ecclesiasticalImpediment notReserved false = false := by
  cases ordinary <;> cases subjectOrPresent <;> cases ecclesiasticalImpediment <;> cases notReserved <;> decide

/-- p2i1: Reserved impediments. -/
def ordersVowDispensationReserved (sacredOrders : Bool) (publicPerpetualChastityVowPontificalInstitute : Bool) : Bool :=
  (sacredOrders || publicPerpetualChastityVowPontificalInstitute)

/-- Sufficient local test: fixing publicPerpetualChastityVowPontificalInstitute = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordersVowDispensationReserved_sufficient (sacredOrders : Bool) :
    ordersVowDispensationReserved sacredOrders true = true := by
  cases sacredOrders <;> decide

/-- p2i2: Reserved crime impediment. -/
def crimeDispensationReserved (crimeImpediment1090 : Bool) : Bool :=
  crimeImpediment1090

end CanonLaw.BookIV.Canon1078
