import Std

namespace CanonLaw.BookII.Canon301

/- Canon 301: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: reserved purposes require erection by competent authority. -/
def reservedErectionGate (reservedPurpose : Bool) (competentEcclesiasticalAuthority : Bool) : Bool :=
  ((!reservedPurpose) || competentEcclesiasticalAuthority)

/-- Sufficient local test: fixing competentEcclesiasticalAuthority = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem reservedErectionGate_sufficient (reservedPurpose : Bool) :
    reservedErectionGate reservedPurpose true = true := by
  cases reservedPurpose <;> decide

/-- §3: public association classification. -/
def publicClassification (erectedByCompetentAuthority : Bool) : Bool :=
  erectedByCompetentAuthority

/-- [p2] Discretionary public erection. -/
def otherSpiritualPurposeErectionGate (competentAuthority : Bool) (otherSpiritualPurpose : Bool) (privateInitiativesInsufficient : Bool) (expedient : Bool) : Bool :=
  (competentAuthority && otherSpiritualPurpose && privateInitiativesInsufficient && expedient)

/-- Sufficient local test: fixing expedient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherSpiritualPurposeErectionGate_blocked (competentAuthority : Bool) (otherSpiritualPurpose : Bool) (privateInitiativesInsufficient : Bool) :
    otherSpiritualPurposeErectionGate competentAuthority otherSpiritualPurpose privateInitiativesInsufficient false = false := by
  cases competentAuthority <;> cases otherSpiritualPurpose <;> cases privateInitiativesInsufficient <;> decide

end CanonLaw.BookII.Canon301
