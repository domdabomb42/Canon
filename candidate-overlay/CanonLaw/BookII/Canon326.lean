import Std

namespace CanonLaw.BookII.Canon326

/- Canon 326: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: discretionary suppression ground; extinction under statutes separate. -/
def suppressionGround (competentAuthority : Bool) (graveDoctrineOrDisciplineHarm : Bool) (scandalToFaithful : Bool) : Bool :=
  (competentAuthority && (graveDoctrineOrDisciplineHarm || scandalToFaithful))

/-- Sufficient local test: fixing competentAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem suppressionGround_blocked (graveDoctrineOrDisciplineHarm : Bool) (scandalToFaithful : Bool) :
    suppressionGround false graveDoctrineOrDisciplineHarm scandalToFaithful = false := by
  cases graveDoctrineOrDisciplineHarm <;> cases scandalToFaithful <;> decide

/-- Sufficient local test: fixing competentAuthority = true, scandalToFaithful = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem suppressionGround_sufficient (graveDoctrineOrDisciplineHarm : Bool) :
    suppressionGround true graveDoctrineOrDisciplineHarm true = true := by
  cases graveDoctrineOrDisciplineHarm <;> decide

/-- [p1] Cessation by statutes distinct from suppression. -/
def privateStatutoryCessation (privateAssociation : Bool) (statutoryCessationCondition : Bool) : Bool :=
  (privateAssociation && statutoryCessationCondition)

/-- Sufficient local test: fixing statutoryCessationCondition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateStatutoryCessation_blocked (privateAssociation : Bool) :
    privateStatutoryCessation privateAssociation false = false := by
  cases privateAssociation <;> decide

/-- [p2] Protect rights and donor intent, not just statutes. -/
def privateGoodsAllocationGate (privateAssociation : Bool) (ceased : Bool) (statutesObserved : Bool) (acquiredRightsRespected : Bool) (donorIntentRespected : Bool) : Bool :=
  (privateAssociation && ceased && statutesObserved && acquiredRightsRespected && donorIntentRespected)

/-- Sufficient local test: fixing donorIntentRespected = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem privateGoodsAllocationGate_blocked (privateAssociation : Bool) (ceased : Bool) (statutesObserved : Bool) (acquiredRightsRespected : Bool) :
    privateGoodsAllocationGate privateAssociation ceased statutesObserved acquiredRightsRespected false = false := by
  cases privateAssociation <;> cases ceased <;> cases statutesObserved <;> cases acquiredRightsRespected <;> decide

end CanonLaw.BookII.Canon326
