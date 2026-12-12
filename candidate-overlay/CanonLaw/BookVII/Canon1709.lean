import Std

namespace CanonLaw.BookVII.Canon1709

/- Canon 1709: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: prohibition arises by law on dispatch of petition. -/
def exerciseOrdersBar (ordinationNullityPetitionSent : Bool) : Bool :=
  ordinationNullityPetitionSent

/-- p1: Send to competent curial authority to decide forum; current dicastery allocation separate. -/
def ordinationNullityReferralDuty (ordinationNullityLibellus : Bool) : Bool :=
  ordinationNullityLibellus

end CanonLaw.BookVII.Canon1709
