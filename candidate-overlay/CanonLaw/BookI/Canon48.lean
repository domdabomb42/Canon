import Std

namespace CanonLaw.BookI.Canon48

/- Canon 48: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Classification; petition is not required by nature. -/
def singularDecree (competentExecutive : Bool) (particularCase : Bool) (decisionOrProvision : Bool) (lawful : Bool) : Bool :=
  (competentExecutive && particularCase && decisionOrProvision && lawful)

/-- Sufficient local test: fixing lawful = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem singularDecree_blocked (competentExecutive : Bool) (particularCase : Bool) (decisionOrProvision : Bool) :
    singularDecree competentExecutive particularCase decisionOrProvision false = false := by
  cases competentExecutive <;> cases particularCase <;> cases decisionOrProvision <;> decide

/-- Petition is not a defining necessary antecedent of this type of decree. -/
def noPetitionEssential (singularDecree : Bool) : Bool :=
  singularDecree

end CanonLaw.BookI.Canon48
