import Std

namespace CanonLaw.BookII.Canon520

/- Canon 520: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §§1–2: entrustment distinct from juridic person holding pastor office. -/
def instituteEntrustmentGate (diocesanBishop : Bool) (clericalInstituteOrSociety : Bool) (superiorConsent : Bool) (priestPastorOrModerator : Bool) (writtenAgreement : Bool) : Bool :=
  (diocesanBishop && clericalInstituteOrSociety && superiorConsent && priestPastorOrModerator && writtenAgreement)

/-- Sufficient local test: fixing writtenAgreement = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instituteEntrustmentGate_blocked (diocesanBishop : Bool) (clericalInstituteOrSociety : Bool) (superiorConsent : Bool) (priestPastorOrModerator : Bool) :
    instituteEntrustmentGate diocesanBishop clericalInstituteOrSociety superiorConsent priestPastorOrModerator false = false := by
  cases diocesanBishop <;> cases clericalInstituteOrSociety <;> cases superiorConsent <;> cases priestPastorOrModerator <;> decide

/-- [p1] Institute entrustment does not constitute juridic person as pastor. -/
def juridicPersonPastorBar (juridicPerson : Bool) (proposedAsPastor : Bool) : Bool :=
  (juridicPerson && proposedAsPastor)

/-- Sufficient local test: fixing proposedAsPastor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem juridicPersonPastorBar_blocked (juridicPerson : Bool) :
    juridicPersonPastorBar juridicPerson false = false := by
  cases juridicPerson <;> decide

/-- [p2] Written agreement for permanent or fixed term, including work, staffing and finance. -/
def instituteParishAgreementDuty (parishEntrustedToInstituteOrSociety : Bool) : Bool :=
  parishEntrustedToInstituteOrSociety

end CanonLaw.BookII.Canon520
