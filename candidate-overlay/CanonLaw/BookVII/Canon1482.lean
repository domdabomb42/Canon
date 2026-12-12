import Std

namespace CanonLaw.BookVII.Canon1482

/- Canon 1482: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: procurator cannot substitute without faculty. -/
def procuratorSubstitutionGate (expressSubstitutionFaculty : Bool) : Bool :=
  expressSubstitutionFaculty

/-- p2: Several procurators with priority arrangement. -/
def multipleProcuratorGate (justCause : Bool) (priorityByPrevention : Bool) : Bool :=
  (justCause && priorityByPrevention)

/-- Sufficient local test: fixing priorityByPrevention = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem multipleProcuratorGate_blocked (justCause : Bool) :
    multipleProcuratorGate justCause false = false := by
  cases justCause <;> decide

/-- p3: Multiple advocates permitted. -/
def multipleAdvocatePermission (party : Bool) (appointsSeveralAdvocates : Bool) : Bool :=
  (party && appointsSeveralAdvocates)

/-- Sufficient local test: fixing appointsSeveralAdvocates = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem multipleAdvocatePermission_blocked (party : Bool) :
    multipleAdvocatePermission party false = false := by
  cases party <;> decide

/-- Default one, just cause for multiple in §2. -/
def singleProcuratorDefault (oneProcurator : Bool) : Bool :=
  oneProcurator

end CanonLaw.BookVII.Canon1482
