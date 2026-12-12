import Std

namespace CanonLaw.BookVI.Canon1337

/- Canon 1337: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: consent with house exception. -/
def residenceOrderConsentGate (ordinaryOfPlaceConsents : Bool) (houseForPenanceOrRehabilitation : Bool) : Bool :=
  (ordinaryOfPlaceConsents || houseForPenanceOrRehabilitation)

/-- Sufficient local test: fixing houseForPenanceOrRehabilitation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residenceOrderConsentGate_sufficient (ordinaryOfPlaceConsents : Bool) :
    residenceOrderConsentGate ordinaryOfPlaceConsents true = true := by
  cases ordinaryOfPlaceConsents <;> decide

/-- Prohibition may affect clerics or religious. -/
def residenceProhibitionSubject (cleric : Bool) (religious : Bool) : Bool :=
  (cleric || religious)

/-- Sufficient local test: fixing religious = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residenceProhibitionSubject_sufficient (cleric : Bool) :
    residenceProhibitionSubject cleric true = true := by
  cases cleric <;> decide

/-- Order differs from prohibition. -/
def residenceOrderSubject (secularCleric : Bool) (religious : Bool) (constitutionPermits : Bool) : Bool :=
  (secularCleric || (religious && constitutionPermits))

/-- Sufficient local test: fixing secularCleric = false, constitutionPermits = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residenceOrderSubject_blocked (religious : Bool) :
    residenceOrderSubject false religious false = false := by
  cases religious <;> decide

/-- Sufficient local test: fixing secularCleric = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem residenceOrderSubject_sufficient (religious : Bool) (constitutionPermits : Bool) :
    residenceOrderSubject true religious constitutionPermits = true := by
  cases religious <;> cases constitutionPermits <;> decide

end CanonLaw.BookVI.Canon1337
