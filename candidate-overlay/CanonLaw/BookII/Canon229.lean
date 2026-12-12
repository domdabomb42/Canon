import Std

namespace CanonLaw.BookII.Canon229

/- Canon 229: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: eligibility to receive teaching mandate from legitimate authority, not actual conferral. -/
def teachingMandateEligibility (layFaithful : Bool) (suitabilityPrescriptsObserved : Bool) : Bool :=
  (layFaithful && suitabilityPrescriptsObserved)

/-- Sufficient local test: fixing suitabilityPrescriptsObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem teachingMandateEligibility_blocked (layFaithful : Bool) :
    teachingMandateEligibility layFaithful false = false := by
  cases layFaithful <;> decide

/-- [p1] Doctrine appropriate to condition and ability. -/
def doctrineFormationDuty (layFaithful : Bool) : Bool :=
  layFaithful

/-- [p1] Separate right to formation. -/
def doctrineFormationRight (layFaithful : Bool) : Bool :=
  layFaithful

/-- [p2] Access to advanced sacred studies; not automatic award of a degree. -/
def advancedSacredStudiesRight (layFaithful : Bool) : Bool :=
  layFaithful

end CanonLaw.BookII.Canon229
