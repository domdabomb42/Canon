import Std

namespace CanonLaw.BookII.Canon408

/- Canon 408: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann368-430_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: duty when requested. -/
def performPontificalsDuty (coadjutorOrAuxiliary : Bool) (requestedByDiocesanBishop : Bool) (justImpediment : Bool) : Bool :=
  (coadjutorOrAuxiliary && requestedByDiocesanBishop && (!justImpediment))

/-- Sufficient local test: fixing justImpediment = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem performPontificalsDuty_blocked (coadjutorOrAuxiliary : Bool) (requestedByDiocesanBishop : Bool) :
    performPontificalsDuty coadjutorOrAuxiliary requestedByDiocesanBishop true = false := by
  cases coadjutorOrAuxiliary <;> cases requestedByDiocesanBishop <;> decide

/-- [p2] Do not habitually entrust such functions to others. -/
def exclusiveAuxiliaryFunctionsPriority (diocesanBishop : Bool) (functionCoadjutorOrAuxiliaryCanPerform : Bool) : Bool :=
  (diocesanBishop && functionCoadjutorOrAuxiliaryCanPerform)

/-- Sufficient local test: fixing functionCoadjutorOrAuxiliaryCanPerform = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem exclusiveAuxiliaryFunctionsPriority_blocked (diocesanBishop : Bool) :
    exclusiveAuxiliaryFunctionsPriority diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon408
