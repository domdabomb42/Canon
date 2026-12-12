import Std

namespace CanonLaw.BookI.Canon127

/- Canon 127: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann124-128_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: local consent gate, separate from convocation and counsel. -/
def groupConsentGate (consentRequired : Bool) (absoluteMajorityPresent : Bool) : Bool :=
  ((!consentRequired) || absoluteMajorityPresent)

/-- Sufficient local test: fixing absoluteMajorityPresent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem groupConsentGate_sufficient (consentRequired : Bool) :
    groupConsentGate consentRequired true = true := by
  cases consentRequired <;> decide

/-- §2 n.1: failure to obtain required individual consent invalidates. -/
def individualConsentInvalidity (consentRequired : Bool) (soughtAll : Bool) (allConsent : Bool) : Bool :=
  (consentRequired && (!(soughtAll && allConsent)))

/-- Sufficient local test: fixing consentRequired = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem individualConsentInvalidity_blocked (soughtAll : Bool) (allConsent : Bool) :
    individualConsentInvalidity false soughtAll allConsent = false := by
  cases soughtAll <;> cases allConsent <;> decide

/-- Sufficient local test: fixing consentRequired = true, allConsent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem individualConsentInvalidity_sufficient (soughtAll : Bool) :
    individualConsentInvalidity true soughtAll false = true := by
  cases soughtAll <;> decide

/-- §2 n.2: counsel not heard invalidates; disagreement alone distinct. -/
def individualCounselInvalidity (counselRequired : Bool) (heardAll : Bool) : Bool :=
  (counselRequired && (!heardAll))

/-- Sufficient local test: fixing heardAll = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem individualCounselInvalidity_blocked (counselRequired : Bool) :
    individualCounselInvalidity counselRequired true = false := by
  cases counselRequired <;> decide

/-- §1: convocation under c.166, limited counsel-only exception. -/
def groupConvocationRequired (groupConsentOrCounselRequired : Bool) (counselOnly : Bool) (properLawOtherwise : Bool) : Bool :=
  (groupConsentOrCounselRequired && (!(counselOnly && properLawOtherwise)))

/-- Sufficient local test: fixing groupConsentOrCounselRequired = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem groupConvocationRequired_blocked (counselOnly : Bool) (properLawOtherwise : Bool) :
    groupConvocationRequired false counselOnly properLawOtherwise = false := by
  cases counselOnly <;> cases properLawOtherwise <;> decide

/-- Sufficient local test: fixing groupConsentOrCounselRequired = true, properLawOtherwise = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem groupConvocationRequired_sufficient (counselOnly : Bool) :
    groupConvocationRequired true counselOnly false = true := by
  cases counselOnly <;> decide

/-- §1: counsel of all must be sought for validity, distinct from vote threshold. -/
def groupCounselGate (groupCounselRequired : Bool) (counselOfAllSought : Bool) : Bool :=
  (groupCounselRequired && counselOfAllSought)

/-- Sufficient local test: fixing counselOfAllSought = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem groupCounselGate_blocked (groupCounselRequired : Bool) :
    groupCounselGate groupCounselRequired false = false := by
  cases groupCounselRequired <;> decide

/-- §2 n.2: departure without prevailing reason barred, not automatic invalidity. -/
def counselDepartureBar (individualCounselRequired : Bool) (heard : Bool) (disagrees : Bool) (overridingReason : Bool) : Bool :=
  (individualCounselRequired && heard && disagrees && (!overridingReason))

/-- Sufficient local test: fixing overridingReason = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem counselDepartureBar_blocked (individualCounselRequired : Bool) (heard : Bool) (disagrees : Bool) :
    counselDepartureBar individualCounselRequired heard disagrees true = false := by
  cases individualCounselRequired <;> cases heard <;> cases disagrees <;> decide

/-- §3: all consulted obliged to offer sincere opinion. -/
def sincereOpinionDuty (consentOrCounselRequired : Bool) : Bool :=
  consentOrCounselRequired

/-- §3: secrecy diligently observed if gravity requires, superior can enforce. -/
def secrecyDuty (consentOrCounselRequired : Bool) (gravityRequires : Bool) : Bool :=
  (consentOrCounselRequired && gravityRequires)

/-- Sufficient local test: fixing gravityRequires = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secrecyDuty_blocked (consentOrCounselRequired : Bool) :
    secrecyDuty consentOrCounselRequired false = false := by
  cases consentOrCounselRequired <;> decide

end CanonLaw.BookI.Canon127
