import Std

namespace CanonLaw.BookII.Canon410

/- Canon 410: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Vacation duration fragment; separate duties for other absence. -/
def vacationGate (coadjutorOrAuxiliary : Bool) (vacationWithinMonth : Bool) : Bool :=
  (coadjutorOrAuxiliary && vacationWithinMonth)

/-- Sufficient local test: fixing vacationWithinMonth = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vacationGate_blocked (coadjutorOrAuxiliary : Bool) :
    vacationGate coadjutorOrAuxiliary false = false := by
  cases coadjutorOrAuxiliary <;> decide

/-- Residence restriction; legitimate absence for office or vacation permitted within law. -/
def coadjutorResidenceDuty (coadjutorOrAuxiliary : Bool) (outsideDiocese : Bool) (legitimateException : Bool) : Bool :=
  (coadjutorOrAuxiliary && outsideDiocese && (!legitimateException))

/-- Sufficient local test: fixing legitimateException = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem coadjutorResidenceDuty_blocked (coadjutorOrAuxiliary : Bool) (outsideDiocese : Bool) :
    coadjutorResidenceDuty coadjutorOrAuxiliary outsideDiocese true = false := by
  cases coadjutorOrAuxiliary <;> cases outsideDiocese <;> decide

end CanonLaw.BookII.Canon410
