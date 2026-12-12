import Std

namespace CanonLaw.BookII.Canon484

/- Canon 484: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 3: document supply and authentication. -/
def authenticCopyDuty (notary : Bool) (legitimateRequest : Bool) (requiredFormalitiesObserved : Bool) : Bool :=
  (notary && legitimateRequest && requiredFormalitiesObserved)

/-- Sufficient local test: fixing requiredFormalitiesObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem authenticCopyDuty_blocked (notary : Bool) (legitimateRequest : Bool) :
    authenticCopyDuty notary legitimateRequest false = false := by
  cases notary <;> cases legitimateRequest <;> decide

/-- [maini1] Prepare acts and instruments concerning relevant juridical business. -/
def notaryActsDraftingDuty (notary : Bool) (matterRequiresNotary : Bool) : Bool :=
  (notary && matterRequiresNotary)

/-- Sufficient local test: fixing matterRequiresNotary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem notaryActsDraftingDuty_blocked (notary : Bool) :
    notaryActsDraftingDuty notary false = false := by
  cases notary <;> decide

/-- [maini2] Faithful record signed with place and date. -/
def notaryRecordFormalitiesDuty (notary : Bool) (recordsProceedings : Bool) : Bool :=
  (notary && recordsProceedings)

/-- Sufficient local test: fixing recordsProceedings = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem notaryRecordFormalitiesDuty_blocked (notary : Bool) :
    notaryRecordFormalitiesDuty notary false = false := by
  cases notary <;> decide

end CanonLaw.BookII.Canon484
