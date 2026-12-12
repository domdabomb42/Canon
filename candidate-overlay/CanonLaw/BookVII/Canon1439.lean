import Std

namespace CanonLaw.BookVII.Canon1439

/- Canon 1439: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1400-1500_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: conference establishes approved second instance. -/
def commonSecondInstanceDuty (interdiocesanFirstInstance : Bool) (notAllSameArchdioceseSuffragans : Bool) : Bool :=
  (interdiocesanFirstInstance && notAllSameArchdioceseSuffragans)

/-- Sufficient local test: fixing notAllSameArchdioceseSuffragans = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem commonSecondInstanceDuty_blocked (interdiocesanFirstInstance : Bool) :
    commonSecondInstanceDuty interdiocesanFirstInstance false = false := by
  cases interdiocesanFirstInstance <;> decide

/-- p2: Establish further second-instance tribunals. -/
def additionalAppellateTribunalGate (conference : Bool) (apostolicApproval : Bool) : Bool :=
  (conference && apostolicApproval)

/-- Sufficient local test: fixing apostolicApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalAppellateTribunalGate_blocked (conference : Bool) :
    additionalAppellateTribunalGate conference false = false := by
  cases conference <;> decide

/-- p3: Corresponding diocesan tribunal governance powers. -/
def conferenceTribunalGovernance (conferenceOrDesignatedBishop : Bool) (tribunalUnder1439 : Bool) : Bool :=
  (conferenceOrDesignatedBishop && tribunalUnder1439)

/-- Sufficient local test: fixing tribunalUnder1439 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem conferenceTribunalGovernance_blocked (conferenceOrDesignatedBishop : Bool) :
    conferenceTribunalGovernance conferenceOrDesignatedBishop false = false := by
  cases conferenceOrDesignatedBishop <;> decide

/-- Conference erection of common second instance with approval; broader §2 separate. -/
def approvedCommonSecondInstance (interdiocesanFirstInstance : Bool) (differentArchdioceses : Bool) (seeApproval : Bool) : Bool :=
  (interdiocesanFirstInstance && differentArchdioceses && seeApproval)

/-- Sufficient local test: fixing seeApproval = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem approvedCommonSecondInstance_blocked (interdiocesanFirstInstance : Bool) (differentArchdioceses : Bool) :
    approvedCommonSecondInstance interdiocesanFirstInstance differentArchdioceses false = false := by
  cases interdiocesanFirstInstance <;> cases differentArchdioceses <;> decide

end CanonLaw.BookVII.Canon1439
