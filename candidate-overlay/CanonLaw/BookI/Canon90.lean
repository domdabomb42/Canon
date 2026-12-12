import Std

namespace CanonLaw.BookI.Canon90

/- Canon 90: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann35-93_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1–2: cause-based illicitness, with doubt exception; distinct from invalidity. -/
def causeIllicit (justReasonableCause : Bool) (sufficiencyDoubt : Bool) : Bool :=
  ((!justReasonableCause) && (!sufficiencyDoubt))

/-- Sufficient local test: fixing sufficiencyDoubt = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem causeIllicit_blocked (justReasonableCause : Bool) :
    causeIllicit justReasonableCause true = false := by
  cases justReasonableCause <;> decide

/-- §1–2: lack of cause invalidates unless legislator/superior; doubt prevents this defect. -/
def causeInvalid (justReasonableCause : Bool) (sufficiencyDoubt : Bool) (legislatorOrSuperior : Bool) : Bool :=
  ((!justReasonableCause) && (!sufficiencyDoubt) && (!legislatorOrSuperior))

/-- Sufficient local test: fixing legislatorOrSuperior = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem causeInvalid_blocked (justReasonableCause : Bool) (sufficiencyDoubt : Bool) :
    causeInvalid justReasonableCause sufficiencyDoubt true = false := by
  cases justReasonableCause <;> cases sufficiencyDoubt <;> decide

/-- §2: doubt on sufficiency alone does not make dispensation invalid or illicit. -/
def doubtValidAndLicitOnCause (sufficiencyDoubt : Bool) : Bool :=
  sufficiencyDoubt

/-- §1: evaluate circumstances and gravity of law when judging just/reasonable cause. -/
def causeConsiderationsRequired (dispensation : Bool) : Bool :=
  dispensation

end CanonLaw.BookI.Canon90
