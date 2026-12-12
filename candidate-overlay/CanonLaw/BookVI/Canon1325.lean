import Std

namespace CanonLaw.BookVI.Canon1325

/- Canon 1325: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Cannot count such ignorance under 1323–1324. -/
def ignoranceExclusion (crassIgnorance : Bool) (supineIgnorance : Bool) (affectedIgnorance : Bool) : Bool :=
  (crassIgnorance || supineIgnorance || affectedIgnorance)

/-- Sufficient local test: fixing affectedIgnorance = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ignoranceExclusion_sufficient (crassIgnorance : Bool) (supineIgnorance : Bool) :
    ignoranceExclusion crassIgnorance supineIgnorance true = true := by
  cases crassIgnorance <;> cases supineIgnorance <;> decide

end CanonLaw.BookVI.Canon1325
