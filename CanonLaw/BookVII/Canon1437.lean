import Std

namespace CanonLaw.BookVII.Canon1437

/- Canon 1437: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: signature required for validity. -/
def notarySignatureGate (notarySignedActs : Bool) : Bool :=
  notarySignedActs

/-- p2: Public trust presumption, not irrebuttable truth. -/
def notarialActPublicTrust (actPreparedByNotary : Bool) : Bool :=
  actPreparedByNotary

/-- Participation independently of signature validity. -/
def notaryParticipationDuty (judicialProcess : Bool) : Bool :=
  judicialProcess

end CanonLaw.BookVII.Canon1437
