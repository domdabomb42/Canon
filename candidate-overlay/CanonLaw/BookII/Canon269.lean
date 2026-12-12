import Std

namespace CanonLaw.BookII.Canon269

/- Canon 269: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Necessary local conditions for bishop allowing incardination. -/
def incardinationPermissionGate (churchNeedOrAdvantage : Bool) (supportPreserved : Bool) (lawfulExcardinationProof : Bool) (testimonials : Bool) (writtenServiceIntent : Bool) : Bool :=
  (churchNeedOrAdvantage && supportPreserved && lawfulExcardinationProof && testimonials && writtenServiceIntent)

/-- Sufficient local test: fixing writtenServiceIntent = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incardinationPermissionGate_blocked (churchNeedOrAdvantage : Bool) (supportPreserved : Bool) (lawfulExcardinationProof : Bool) (testimonials : Bool) :
    incardinationPermissionGate churchNeedOrAdvantage supportPreserved lawfulExcardinationProof testimonials false = false := by
  cases churchNeedOrAdvantage <;> cases supportPreserved <;> cases lawfulExcardinationProof <;> cases testimonials <;> decide

/-- [maini1] Church need or advantage and provision for decent support. -/
def incardinationChurchNeedSupportGate (needOrAdvantage : Bool) (decentSupport : Bool) : Bool :=
  (needOrAdvantage && decentSupport)

/-- Sufficient local test: fixing decentSupport = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incardinationChurchNeedSupportGate_blocked (needOrAdvantage : Bool) :
    incardinationChurchNeedSupportGate needOrAdvantage false = false := by
  cases needOrAdvantage <;> decide

/-- [maini2] Documents and testimonials, secrecy if necessary. -/
def incardinationDocumentGate (lawfulExcardinationProof : Bool) (suitableTestimonials : Bool) : Bool :=
  (lawfulExcardinationProof && suitableTestimonials)

/-- Sufficient local test: fixing suitableTestimonials = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incardinationDocumentGate_blocked (lawfulExcardinationProof : Bool) :
    incardinationDocumentGate lawfulExcardinationProof false = false := by
  cases lawfulExcardinationProof <;> decide

/-- [maini3] Written intention to serve new church under law. -/
def incardinationWrittenIntentGate (clericWrittenDeclaration : Bool) (serviceNewChurch : Bool) : Bool :=
  (clericWrittenDeclaration && serviceNewChurch)

/-- Sufficient local test: fixing serviceNewChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incardinationWrittenIntentGate_blocked (clericWrittenDeclaration : Bool) :
    incardinationWrittenIntentGate clericWrittenDeclaration false = false := by
  cases clericWrittenDeclaration <;> decide

end CanonLaw.BookII.Canon269
