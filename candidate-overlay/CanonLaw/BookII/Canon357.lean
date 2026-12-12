import Std

namespace CanonLaw.BookII.Canon357

/- Canon 357: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: limited personal exemption. -/
def localPersonalExemption (cardinal : Bool) (outsideRome : Bool) (outsideOwnDiocese : Bool) (personalMatter : Bool) : Bool :=
  (cardinal && outsideRome && outsideOwnDiocese && personalMatter)

/-- Sufficient local test: fixing personalMatter = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem localPersonalExemption_blocked (cardinal : Bool) (outsideRome : Bool) (outsideOwnDiocese : Bool) :
    localPersonalExemption cardinal outsideRome outsideOwnDiocese false = false := by
  cases cardinal <;> cases outsideRome <;> cases outsideOwnDiocese <;> decide

/-- [p1] Title confers no governance, administrative or disciplinary intervention. -/
def titularChurchGovernanceBar (cardinal : Bool) (assignedTitle : Bool) (claimGovernanceByTitle : Bool) : Bool :=
  (cardinal && assignedTitle && claimGovernanceByTitle)

/-- Sufficient local test: fixing claimGovernanceByTitle = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem titularChurchGovernanceBar_blocked (cardinal : Bool) (assignedTitle : Bool) :
    titularChurchGovernanceBar cardinal assignedTitle false = false := by
  cases cardinal <;> cases assignedTitle <;> decide

/-- [p1] Promote welfare through counsel and patronage. -/
def titularChurchPatronageDuty (cardinal : Bool) (titlePossessed : Bool) : Bool :=
  (cardinal && titlePossessed)

/-- Sufficient local test: fixing titlePossessed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem titularChurchPatronageDuty_blocked (cardinal : Bool) :
    titularChurchPatronageDuty cardinal false = false := by
  cases cardinal <;> decide

end CanonLaw.BookII.Canon357
