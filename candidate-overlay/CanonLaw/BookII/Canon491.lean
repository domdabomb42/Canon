import Std

namespace CanonLaw.BookII.Canon491

/- Canon 491: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: preservation of historical material. -/
def historicalArchiveDuty (diocesanBishop : Bool) : Bool :=
  diocesanBishop

/-- [p1] Preserve documents and duplicate inventory in local and diocesan archives. -/
def localChurchArchiveDuplicateInventoryDuty (diocesanBishop : Bool) (churchArchiveInTerritory : Bool) : Bool :=
  (diocesanBishop && churchArchiveInTerritory)

/-- Sufficient local test: fixing churchArchiveInTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem localChurchArchiveDuplicateInventoryDuty_blocked (diocesanBishop : Bool) :
    localChurchArchiveDuplicateInventoryDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p3] Observe bishop's norms. -/
def localArchiveInspectionNormsDuty (inspectOrRemoveChurchArchiveDocument : Bool) : Bool :=
  inspectOrRemoveChurchArchiveDocument

/-- [p1] Preserve archive and inventories in local and diocesan archives. -/
def churchArchiveDuplicateInventoryDuty (diocesanBishop : Bool) (churchArchiveInTerritory : Bool) : Bool :=
  (diocesanBishop && churchArchiveInTerritory)

/-- Sufficient local test: fixing churchArchiveInTerritory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem churchArchiveDuplicateInventoryDuty_blocked (diocesanBishop : Bool) :
    churchArchiveDuplicateInventoryDuty diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon491
