import Std

namespace CanonLaw.BookV.Canon1267

/- Canon 1267: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: apply only to donor's specified purpose. -/
def donationPurposeRestriction (specifiedPurposeOffering : Bool) : Bool :=
  specifiedPurposeOffering

/-- §1: rebuttable recipient presumption applies also to private juridic persons. -/
def juridicRecipientPresumption (giftToSuperiorOrAdministrator : Bool) (ecclesialJuridicPerson : Bool) (contraryEstablished : Bool) : Bool :=
  (giftToSuperiorOrAdministrator && ecclesialJuridicPerson && (!contraryEstablished))

/-- Sufficient local test: fixing contraryEstablished = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem juridicRecipientPresumption_blocked (giftToSuperiorOrAdministrator : Bool) (ecclesialJuridicPerson : Bool) :
    juridicRecipientPresumption giftToSuperiorOrAdministrator ecclesialJuridicPerson true = false := by
  cases giftToSuperiorOrAdministrator <;> cases ecclesialJuridicPerson <;> decide

/-- §2: just cause and, where required, Ordinary's permission. -/
def refusalBar (offeringUnderParagraph1 : Bool) (justCause : Bool) (greaterImportance : Bool) (publicJuridicPerson : Bool) (ordinaryPermission : Bool) : Bool :=
  (offeringUnderParagraph1 && ((!justCause) || (greaterImportance && publicJuridicPerson && (!ordinaryPermission))))

/-- Sufficient local test: fixing offeringUnderParagraph1 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem refusalBar_blocked (justCause : Bool) (greaterImportance : Bool) (publicJuridicPerson : Bool) (ordinaryPermission : Bool) :
    refusalBar false justCause greaterImportance publicJuridicPerson ordinaryPermission = false := by
  cases justCause <;> cases greaterImportance <;> cases publicJuridicPerson <;> cases ordinaryPermission <;> decide

/-- Sufficient local test: fixing offeringUnderParagraph1 = true, justCause = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem refusalBar_sufficient (greaterImportance : Bool) (publicJuridicPerson : Bool) (ordinaryPermission : Bool) :
    refusalBar true false greaterImportance publicJuridicPerson ordinaryPermission = true := by
  cases greaterImportance <;> cases publicJuridicPerson <;> cases ordinaryPermission <;> decide

/-- §2: permission for acceptance of encumbered gift; c.1295 additionally applicable. -/
def burdenedGiftPermissionRequired (offeringUnderParagraph1 : Bool) (burdenOrCondition : Bool) : Bool :=
  (offeringUnderParagraph1 && burdenOrCondition)

/-- Sufficient local test: fixing burdenOrCondition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem burdenedGiftPermissionRequired_blocked (offeringUnderParagraph1 : Bool) :
    burdenedGiftPermissionRequired offeringUnderParagraph1 false = false := by
  cases offeringUnderParagraph1 <;> decide

end CanonLaw.BookV.Canon1267
