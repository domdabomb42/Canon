import Std

namespace CanonLaw.BookVI.Canon1361

/- Canon 1361: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: written remission norm. -/
def externalRemissionWritingDuty (externalForum : Bool) (noGraveReasonOtherwise : Bool) : Bool :=
  (externalForum && noGraveReasonOtherwise)

/-- Sufficient local test: fixing noGraveReasonOtherwise = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem externalRemissionWritingDuty_blocked (externalForum : Bool) :
    externalRemissionWritingDuty externalForum false = false := by
  cases externalForum <;> decide

/-- Absence or condition does not alone bar remission. -/
def absentOrConditionalRemissionRoute (competentRemitter : Bool) (recipientAbsent : Bool) (conditionalRemission : Bool) : Bool :=
  (competentRemitter && (recipientAbsent || conditionalRemission))

/-- Sufficient local test: fixing competentRemitter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absentOrConditionalRemissionRoute_blocked (recipientAbsent : Bool) (conditionalRemission : Bool) :
    absentOrConditionalRemissionRoute false recipientAbsent conditionalRemission = false := by
  cases recipientAbsent <;> cases conditionalRemission <;> decide

/-- Sufficient local test: fixing competentRemitter = true, conditionalRemission = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem absentOrConditionalRemissionRoute_sufficient (recipientAbsent : Bool) :
    absentOrConditionalRemissionRoute true recipientAbsent true = true := by
  cases recipientAbsent <;> decide

/-- Limited exception to confidentiality of petition and remission. -/
def remissionPublicationException (publicationProtectsGoodName : Bool) (necessaryToRepairScandal : Bool) : Bool :=
  (publicationProtectsGoodName || necessaryToRepairScandal)

/-- Sufficient local test: fixing necessaryToRepairScandal = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem remissionPublicationException_sufficient (publicationProtectsGoodName : Bool) :
    remissionPublicationException publicationProtectsGoodName true = true := by
  cases publicationProtectsGoodName <;> decide

/-- Remission barred until repair judged adequate; distinct from repentance. -/
def unrepairedHarmRemissionBar (harmNotRepairedInOrdinaryJudgment : Bool) : Bool :=
  harmNotRepairedInOrdinaryJudgment

/-- May urge repair through listed penalties; general conditions separate. -/
def restitutionEncouragementGate (harmOrRestitutionOwed : Bool) : Bool :=
  harmOrRestitutionOwed

end CanonLaw.BookVI.Canon1361
