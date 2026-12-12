import Std

namespace CanonLaw.BookIII.Canon775

/- Canon 775: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- 2022 amended §2: confirmation not former approval wording. -/
def conferenceCatechismGate (conferenceJudgesUseful : Bool) (priorApostolicConfirmation : Bool) : Bool :=
  (conferenceJudgesUseful && priorApostolicConfirmation)

/-- Sufficient local test: fixing priorApostolicConfirmation = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conferenceCatechismGate_blocked (conferenceJudgesUseful : Bool) :
    conferenceCatechismGate conferenceJudgesUseful false = false := by
  cases conferenceJudgesUseful <;> decide

/-- [p1] Issue norms respecting See's prescriptions; supply materials and coordinate work. -/
def diocesanCatechesisCoordinationDuty (diocesanBishop : Bool) : Bool :=
  diocesanBishop

/-- [p1] Local catechism preparation where appropriate. -/
def diocesanCatechismPreparationRoute (diocesanBishop : Bool) (opportune : Bool) : Bool :=
  (diocesanBishop && opportune)

/-- Sufficient local test: fixing opportune = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanCatechismPreparationRoute_blocked (diocesanBishop : Bool) :
    diocesanCatechismPreparationRoute diocesanBishop false = false := by
  cases diocesanBishop <;> decide

/-- [p3] Optional catechetical office primarily assisting dioceses. -/
def conferenceCatechesisOfficeCompetence (conference : Bool) : Bool :=
  conference

end CanonLaw.BookIII.Canon775
