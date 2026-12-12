import Std

namespace CanonLaw.BookI.Canon6

/- Canon 6: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann1-6_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 n.1: abrogation of the 1917 Code at entry into force. -/
def abrogates1917 (atTransition : Bool) (oldCode : Bool) : Bool :=
  (atTransition && oldCode)

/-- Sufficient local test: fixing oldCode = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem abrogates1917_blocked (atTransition : Bool) :
    abrogates1917 atTransition false = false := by
  cases atTransition <;> decide

/-- §1 n.2: prior contrary law; exception reserved to particular law. -/
def abrogatesContrary (atTransition : Bool) (contrary : Bool) (particular : Bool) (expressException : Bool) : Bool :=
  (atTransition && contrary && (!(particular && expressException)))

/-- Sufficient local test: fixing contrary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem abrogatesContrary_blocked (atTransition : Bool) (particular : Bool) (expressException : Bool) :
    abrogatesContrary atTransition false particular expressException = false := by
  cases atTransition <;> cases particular <;> cases expressException <;> decide

/-- Sufficient local test: fixing atTransition = true, contrary = true, expressException = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem abrogatesContrary_sufficient (particular : Bool) :
    abrogatesContrary true true particular false = true := by
  cases particular <;> decide

/-- §1 n.3: prior Apostolic See penal legislation not received in new Code. -/
def abrogatesPenal (atTransition : Bool) (penal : Bool) (apostolic : Bool) (received : Bool) : Bool :=
  (atTransition && penal && apostolic && (!received))

/-- Sufficient local test: fixing received = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem abrogatesPenal_blocked (atTransition : Bool) (penal : Bool) (apostolic : Bool) :
    abrogatesPenal atTransition penal apostolic true = false := by
  cases atTransition <;> cases penal <;> cases apostolic <;> decide

/-- §1 n.4: universal discipline on completely reordered subject. -/
def abrogatesDiscipline (atTransition : Bool) (universal : Bool) (disciplinary : Bool) (whollyReordered : Bool) : Bool :=
  (atTransition && universal && disciplinary && whollyReordered)

/-- Sufficient local test: fixing whollyReordered = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem abrogatesDiscipline_blocked (atTransition : Bool) (universal : Bool) (disciplinary : Bool) :
    abrogatesDiscipline atTransition universal disciplinary false = false := by
  cases atTransition <;> cases universal <;> cases disciplinary <;> decide

/-- §2: interpretive obligation, not automatic incorporation of prior text. -/
def traditionRequired (repeatsPriorLaw : Bool) : Bool :=
  repeatsPriorLaw

end CanonLaw.BookI.Canon6
