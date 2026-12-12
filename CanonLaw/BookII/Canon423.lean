import Std

namespace CanonLaw.BookII.Canon423

/- Canon 423: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: only one may be selected. -/
def multipleAdministratorsInvalid (election : Bool) (administratorCount : Nat) : Bool :=
  (election && (!(decide (administratorCount = 1))))

/-- [p2] Finance council elects temporary finance officer; no concurrent holding. -/
def financeOfficerReplacementDuty (financeOfficerElectedAdministrator : Bool) : Bool :=
  financeOfficerElectedAdministrator

end CanonLaw.BookII.Canon423
