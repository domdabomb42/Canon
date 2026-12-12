import Std

namespace CanonLaw.BookII.Canon555

/- Canon 555: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: spiritual/material assistance. -/
def sickPastorSupportDuty (vicarForane : Bool) (pastorInDistrict : Bool) (gravelyIll : Bool) : Bool :=
  (vicarForane && pastorInDistrict && gravelyIll)

/-- Sufficient local test: fixing gravelyIll = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem sickPastorSupportDuty_blocked (vicarForane : Bool) (pastorInDistrict : Bool) :
    sickPastorSupportDuty vicarForane pastorInDistrict false = false := by
  cases vicarForane <;> cases pastorInDistrict <;> decide

/-- [p1i1] Common pastoral activity. -/
def deanPastoralCoordinationDuty (vicarForane : Bool) : Bool :=
  vicarForane

/-- [p1i2] Diligence and clerical life. -/
def deanClericalVigilanceDuty (vicarForane : Bool) : Bool :=
  vicarForane

/-- [p1i3] Liturgy, furnishings, registers, goods and rectory care. -/
def deanLiturgyRecordsGoodsVigilance (vicarForane : Bool) : Bool :=
  vicarForane

/-- [p3] Preserve records, furnishings and other church goods. -/
def deanDeathRecordsProtectionDuty (vicarForane : Bool) (pastorIllOrDead : Bool) : Bool :=
  (vicarForane && pastorIllOrDead)

/-- Sufficient local test: fixing pastorIllOrDead = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deanDeathRecordsProtectionDuty_blocked (vicarForane : Bool) :
    deanDeathRecordsProtectionDuty vicarForane false = false := by
  cases vicarForane <;> decide

/-- [p4] Visit under diocesan bishop's determination. -/
def deanParishVisitationDuty (vicarForane : Bool) : Bool :=
  vicarForane

/-- [p1] General district responsibility in addition to particular law. -/
def vicarForaneDistrictDuty (vicarForane : Bool) : Bool :=
  vicarForane

/-- [p2] Specific clergy support responsibilities. -/
def vicarForaneClergySupportDuty (vicarForane : Bool) (clergyInDistrict : Bool) : Bool :=
  (vicarForane && clergyInDistrict)

/-- Sufficient local test: fixing clergyInDistrict = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem vicarForaneClergySupportDuty_blocked (vicarForane : Bool) :
    vicarForaneClergySupportDuty vicarForane false = false := by
  cases vicarForane <;> decide

/-- [p2i1] Promote attendance at prescribed formation programs. -/
def deanContinuingEducationDuty (vicarForane : Bool) (clergyInDistrict : Bool) : Bool :=
  (vicarForane && clergyInDistrict)

/-- Sufficient local test: fixing clergyInDistrict = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deanContinuingEducationDuty_blocked (vicarForane : Bool) :
    deanContinuingEducationDuty vicarForane false = false := by
  cases vicarForane <;> decide

/-- [p2i2] Provide spiritual support, especially for priests in difficulties. -/
def deanSpiritualSupportDuty (vicarForane : Bool) (priestsInDistrict : Bool) : Bool :=
  (vicarForane && priestsInDistrict)

/-- Sufficient local test: fixing priestsInDistrict = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem deanSpiritualSupportDuty_blocked (vicarForane : Bool) :
    deanSpiritualSupportDuty vicarForane false = false := by
  cases vicarForane <;> decide

end CanonLaw.BookII.Canon555
