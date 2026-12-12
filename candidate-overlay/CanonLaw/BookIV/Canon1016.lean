import Std

namespace CanonLaw.BookIV.Canon1016

/- Canon 1016: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann998-1165_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Proper bishop for secular priestly ordination. -/
def secularPresbyterProperBishop (dioceseOfIncardination : Bool) : Bool :=
  dioceseOfIncardination

/-- Proper bishop for secular diaconate; presbyterate incardination separate. -/
def secularDeaconProperBishop (domicileDiocese : Bool) (intendedServiceDiocese : Bool) : Bool :=
  (domicileDiocese || intendedServiceDiocese)

/-- Sufficient local test: fixing intendedServiceDiocese = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem secularDeaconProperBishop_sufficient (domicileDiocese : Bool) :
    secularDeaconProperBishop domicileDiocese true = true := by
  cases domicileDiocese <;> decide

end CanonLaw.BookIV.Canon1016
