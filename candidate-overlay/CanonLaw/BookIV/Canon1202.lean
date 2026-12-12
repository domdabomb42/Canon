import Std

namespace CanonLaw.BookIV.Canon1202

/- Canon 1202: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann1191-1204_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Enumerated cessation grounds. -/
def oathCessation (beneficiaryRemits : Bool) (matterSubstantiallyChanged : Bool) (evilIndifferentOrImpedingGreaterGood : Bool) (purposeOrConditionCeases : Bool) (dispensedOrCommuted : Bool) : Bool :=
  (beneficiaryRemits || matterSubstantiallyChanged || evilIndifferentOrImpedingGreaterGood || purposeOrConditionCeases || dispensedOrCommuted)

/-- Sufficient local test: fixing dispensedOrCommuted = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem oathCessation_sufficient (beneficiaryRemits : Bool) (matterSubstantiallyChanged : Bool) (evilIndifferentOrImpedingGreaterGood : Bool) (purposeOrConditionCeases : Bool) :
    oathCessation beneficiaryRemits matterSubstantiallyChanged evilIndifferentOrImpedingGreaterGood purposeOrConditionCeases true = true := by
  cases beneficiaryRemits <;> cases matterSubstantiallyChanged <;> cases evilIndifferentOrImpedingGreaterGood <;> cases purposeOrConditionCeases <;> decide

/-- maini1: Cessation ground. -/
def beneficiaryRemissionCessation (beneficiaryRemits : Bool) : Bool :=
  beneficiaryRemits

/-- maini2: Cessation ground. -/
def changedMatterOathCessation (substantialChange : Bool) (changedCircumstancesMakesEvilOrIndifferentOrBlocksGreaterGood : Bool) : Bool :=
  (substantialChange || changedCircumstancesMakesEvilOrIndifferentOrBlocksGreaterGood)

/-- Sufficient local test: fixing changedCircumstancesMakesEvilOrIndifferentOrBlocksGreaterGood = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem changedMatterOathCessation_sufficient (substantialChange : Bool) :
    changedMatterOathCessation substantialChange true = true := by
  cases substantialChange <;> decide

/-- maini3: Cessation ground. -/
def purposeConditionOathCessation (purposeCeases : Bool) (conditionCeases : Bool) : Bool :=
  (purposeCeases || conditionCeases)

/-- Sufficient local test: fixing conditionCeases = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem purposeConditionOathCessation_sufficient (purposeCeases : Bool) :
    purposeConditionOathCessation purposeCeases true = true := by
  cases purposeCeases <;> decide

/-- maini4: Cessation ground subject to 1203. -/
def dispensationCommutationOathCessation (lawfulDispensation : Bool) (lawfulCommutation : Bool) : Bool :=
  (lawfulDispensation || lawfulCommutation)

/-- Sufficient local test: fixing lawfulCommutation = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dispensationCommutationOathCessation_sufficient (lawfulDispensation : Bool) :
    dispensationCommutationOathCessation lawfulDispensation true = true := by
  cases lawfulDispensation <;> decide

end CanonLaw.BookIV.Canon1202
