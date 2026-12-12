import Std

namespace CanonLaw.BookII.Canon336

/- Canon 336: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Both consecration and hierarchical communion matter. -/
def collegialMembership (episcopalConsecration : Bool) (hierarchicalCommunion : Bool) : Bool :=
  (episcopalConsecration && hierarchicalCommunion)

/-- Sufficient local test: fixing hierarchicalCommunion = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem collegialMembership_blocked (episcopalConsecration : Bool) :
    collegialMembership episcopalConsecration false = false := by
  cases episcopalConsecration <;> decide

/-- Gate for collective supreme power; does not establish valid individual acts. -/
def headRequired (collegeActs : Bool) (headParticipates : Bool) : Bool :=
  (collegeActs && headParticipates)

/-- Sufficient local test: fixing headParticipates = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem headRequired_blocked (collegeActs : Bool) :
    headRequired collegeActs false = false := by
  cases collegeActs <;> decide

end CanonLaw.BookII.Canon336
