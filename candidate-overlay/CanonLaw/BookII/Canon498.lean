import Std

namespace CanonLaw.BookII.Canon498

/- Canon 498: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: statutory active/passive franchise. -/
def electoralRight (secularIncardinated : Bool) (priestOtherCategory : Bool) (resident : Bool) (officeForDiocese : Bool) : Bool :=
  (secularIncardinated || (priestOtherCategory && resident && officeForDiocese))

/-- Sufficient local test: fixing secularIncardinated = false, officeForDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem electoralRight_blocked (priestOtherCategory : Bool) (resident : Bool) :
    electoralRight false priestOtherCategory resident false = false := by
  cases priestOtherCategory <;> cases resident <;> decide

/-- Sufficient local test: fixing secularIncardinated = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem electoralRight_sufficient (priestOtherCategory : Bool) (resident : Bool) (officeForDiocese : Bool) :
    electoralRight true priestOtherCategory resident officeForDiocese = true := by
  cases priestOtherCategory <;> cases resident <;> cases officeForDiocese <;> decide

/-- [p1i1] Active and passive election rights. -/
def incardinatedPriestElectoralRight (secularPriest : Bool) (incardinatedInDiocese : Bool) : Bool :=
  (secularPriest && incardinatedInDiocese)

/-- Sufficient local test: fixing incardinatedInDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem incardinatedPriestElectoralRight_blocked (secularPriest : Bool) :
    incardinatedPriestElectoralRight secularPriest false = false := by
  cases secularPriest <;> decide

/-- [p1i2] Resident nonincardinated or institute/society priest in diocesan service. -/
def nonIncardinatedPriestElectoralRight (qualifyingPriest : Bool) (residesInDiocese : Bool) (officeForDioceseGood : Bool) : Bool :=
  (qualifyingPriest && residesInDiocese && officeForDioceseGood)

/-- Sufficient local test: fixing officeForDioceseGood = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonIncardinatedPriestElectoralRight_blocked (qualifyingPriest : Bool) (residesInDiocese : Bool) :
    nonIncardinatedPriestElectoralRight qualifyingPriest residesInDiocese false = false := by
  cases qualifyingPriest <;> cases residesInDiocese <;> decide

/-- [p2] Additional right via statutes. -/
def additionalPriestElectoralRight (priest : Bool) (domicileOrQuasiDomicile : Bool) (statutesGrant : Bool) : Bool :=
  (priest && domicileOrQuasiDomicile && statutesGrant)

/-- Sufficient local test: fixing statutesGrant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalPriestElectoralRight_blocked (priest : Bool) (domicileOrQuasiDomicile : Bool) :
    additionalPriestElectoralRight priest domicileOrQuasiDomicile false = false := by
  cases priest <;> cases domicileOrQuasiDomicile <;> decide

end CanonLaw.BookII.Canon498
