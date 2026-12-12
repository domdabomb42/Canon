import Std

namespace CanonLaw.BookII.Canon351

/- Canon 351: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§2–3: rights and duties do not accrue while name reserved; precedence separately calculated. -/
def cardinalRightsAfterPublication (createdCardinal : Bool) (namePublished : Bool) : Bool :=
  (createdCardinal && namePublished)

/-- Sufficient local test: fixing namePublished = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cardinalRightsAfterPublication_blocked (createdCardinal : Bool) :
    cardinalRightsAfterPublication createdCardinal false = false := by
  cases createdCardinal <;> decide

/-- [p1] Local selection qualifications; bishop consecration required if not already bishop. -/
def cardinalSelectionQualifications (presbyter : Bool) (outstandingDoctrineMoralsPietyPrudence : Bool) (papalSelection : Bool) : Bool :=
  (presbyter && outstandingDoctrineMoralsPietyPrudence && papalSelection)

/-- Sufficient local test: fixing papalSelection = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cardinalSelectionQualifications_blocked (presbyter : Bool) (outstandingDoctrineMoralsPietyPrudence : Bool) :
    cardinalSelectionQualifications presbyter outstandingDoctrineMoralsPietyPrudence false = false := by
  cases presbyter <;> cases outstandingDoctrineMoralsPietyPrudence <;> decide

/-- [p1] Consecration duty; dispensations not resolved. -/
def cardinalEpiscopalConsecrationDuty (promotedCardinal : Bool) (alreadyBishop : Bool) : Bool :=
  (promotedCardinal && (!alreadyBishop))

/-- Sufficient local test: fixing alreadyBishop = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem cardinalEpiscopalConsecrationDuty_blocked (promotedCardinal : Bool) :
    cardinalEpiscopalConsecrationDuty promotedCardinal true = false := by
  cases promotedCardinal <;> decide

/-- [p3] Precedence from reservation date after publication; no interim rights or duties. -/
def reservedNamePrecedence (cardinalCreatedInPectore : Bool) (nameLaterPublished : Bool) : Bool :=
  (cardinalCreatedInPectore && nameLaterPublished)

/-- Sufficient local test: fixing nameLaterPublished = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reservedNamePrecedence_blocked (cardinalCreatedInPectore : Bool) :
    reservedNamePrecedence cardinalCreatedInPectore false = false := by
  cases cardinalCreatedInPectore <;> decide

end CanonLaw.BookII.Canon351
