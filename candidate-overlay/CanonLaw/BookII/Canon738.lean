import Std

namespace CanonLaw.BookII.Canon738

/- Canon 738: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann731-746_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: external domain distinct from internal life. -/
def bishopAuthorityDomain (societyMember : Bool) (publicWorship : Bool) (careOfSouls : Bool) (apostolicWork : Bool) : Bool :=
  (societyMember && (publicWorship || careOfSouls || apostolicWork))

/-- Sufficient local test: fixing societyMember = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopAuthorityDomain_blocked (publicWorship : Bool) (careOfSouls : Bool) (apostolicWork : Bool) :
    bishopAuthorityDomain false publicWorship careOfSouls apostolicWork = false := by
  cases publicWorship <;> cases careOfSouls <;> cases apostolicWork <;> decide

/-- Sufficient local test: fixing societyMember = true, apostolicWork = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem bishopAuthorityDomain_sufficient (publicWorship : Bool) (careOfSouls : Bool) :
    bishopAuthorityDomain true publicWorship careOfSouls true = true := by
  cases publicWorship <;> cases careOfSouls <;> decide

/-- [p1] Subject to own moderators under constitutions. -/
def societyInternalGovernanceDuty (societyMember : Bool) (internalLifeOrDiscipline : Bool) : Bool :=
  (societyMember && internalLifeOrDiscipline)

/-- Sufficient local test: fixing internalLifeOrDiscipline = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem societyInternalGovernanceDuty_blocked (societyMember : Bool) :
    societyInternalGovernanceDuty societyMember false = false := by
  cases societyMember <;> decide

/-- [p3] Define relationship with bishop by constitutions or agreements. -/
def diocesanIncardinatedSocietyRelationsDuty (societyMember : Bool) (incardinatedInDiocese : Bool) : Bool :=
  (societyMember && incardinatedInDiocese)

/-- Sufficient local test: fixing incardinatedInDiocese = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem diocesanIncardinatedSocietyRelationsDuty_blocked (societyMember : Bool) :
    diocesanIncardinatedSocietyRelationsDuty societyMember false = false := by
  cases societyMember <;> decide

end CanonLaw.BookII.Canon738
