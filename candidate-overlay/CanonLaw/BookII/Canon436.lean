import Std

namespace CanonLaw.BookII.Canon436

/- Canon 436: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1 n.2: exception to no general governance. -/
def suffraganVisitationGate (metropolitan : Bool) (suffraganNeglected : Bool) (causeApprovedByHolySee : Bool) : Bool :=
  (metropolitan && suffraganNeglected && causeApprovedByHolySee)

/-- Sufficient local test: fixing causeApprovedByHolySee = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem suffraganVisitationGate_blocked (metropolitan : Bool) (suffraganNeglected : Bool) :
    suffraganVisitationGate metropolitan suffraganNeglected false = false := by
  cases metropolitan <;> cases suffraganNeglected <;> decide

/-- [p1i1] Monitor faith and discipline; notify pope of abuses. -/
def metropolitanVigilanceDuty (metropolitan : Bool) (suffraganDiocese : Bool) : Bool :=
  (metropolitan && suffraganDiocese)

/-- Sufficient local test: fixing suffraganDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem metropolitanVigilanceDuty_blocked (metropolitan : Bool) :
    metropolitanVigilanceDuty metropolitan false = false := by
  cases metropolitan <;> decide

/-- [p1i3] Cross-reference to default designation competence. -/
def metropolitanAdministratorDesignation (metropolitan : Bool) (designationConditions421Or425 : Bool) : Bool :=
  (metropolitan && designationConditions421Or425)

/-- Sufficient local test: fixing designationConditions421Or425 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem metropolitanAdministratorDesignation_blocked (metropolitan : Bool) :
    metropolitanAdministratorDesignation metropolitan false = false := by
  cases metropolitan <;> decide

/-- [p2] Specific grant, not general superior jurisdiction. -/
def additionalMetropolitanPowerGate (metropolitan : Bool) (apostolicGrant : Bool) (particularLawDefinesPower : Bool) : Bool :=
  (metropolitan && apostolicGrant && particularLawDefinesPower)

/-- Sufficient local test: fixing particularLawDefinesPower = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem additionalMetropolitanPowerGate_blocked (metropolitan : Bool) (apostolicGrant : Bool) :
    additionalMetropolitanPowerGate metropolitan apostolicGrant false = false := by
  cases metropolitan <;> cases apostolicGrant <;> decide

/-- [p3] No other governance powers from metropolitan title alone. -/
def metropolitanSacredFunctionGate (metropolitan : Bool) (suffraganChurch : Bool) (cathedral : Bool) (bishopInformed : Bool) : Bool :=
  (metropolitan && suffraganChurch && ((!cathedral) || bishopInformed))

/-- Sufficient local test: fixing suffraganChurch = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem metropolitanSacredFunctionGate_blocked (metropolitan : Bool) (cathedral : Bool) (bishopInformed : Bool) :
    metropolitanSacredFunctionGate metropolitan false cathedral bishopInformed = false := by
  cases metropolitan <;> cases cathedral <;> cases bishopInformed <;> decide

/-- Sufficient local test: fixing metropolitan = true, suffraganChurch = true, bishopInformed = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem metropolitanSacredFunctionGate_sufficient (cathedral : Bool) :
    metropolitanSacredFunctionGate true true cathedral true = true := by
  cases cathedral <;> decide

/-- [p1] Enumerated competence, not general ordinary governance. -/
def metropolitanSuffraganCompetenceScope (metropolitan : Bool) (suffraganDiocese : Bool) : Bool :=
  (metropolitan && suffraganDiocese)

/-- Sufficient local test: fixing suffraganDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem metropolitanSuffraganCompetenceScope_blocked (metropolitan : Bool) :
    metropolitanSuffraganCompetenceScope metropolitan false = false := by
  cases metropolitan <;> decide

end CanonLaw.BookII.Canon436
