import Std

namespace CanonLaw.BookVI.Canon1313

/- Canon 1313: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: penalty immediately lapses. -/
def laterPenaltyLapse (laterLawRemovesLawOrPenalty : Bool) : Bool :=
  laterLawRemovesLawOrPenalty

/-- §1: apply more favorable law; comparison externally adjudicated. -/
def moreFavorableLawDuty (lawChangedAfterOffence : Bool) (laterMoreFavorable : Bool) : Bool :=
  (lawChangedAfterOffence && laterMoreFavorable)

/-- Sufficient local test: fixing laterMoreFavorable = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem moreFavorableLawDuty_blocked (lawChangedAfterOffence : Bool) :
    moreFavorableLawDuty lawChangedAfterOffence false = false := by
  cases lawChangedAfterOffence <;> decide

end CanonLaw.BookVI.Canon1313
