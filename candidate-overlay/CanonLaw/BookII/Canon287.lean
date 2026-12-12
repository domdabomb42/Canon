import Std

namespace CanonLaw.BookII.Canon287

/- Canon 287: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: qualified restriction with Church-rights/common-good exception and c.288. -/
def activePoliticsBar (cleric : Bool) (activePartyOrUnionLeadership : Bool) (competentJudgmentNecessity : Bool) (applicableUnder288 : Bool) : Bool :=
  (cleric && activePartyOrUnionLeadership && (!competentJudgmentNecessity) && applicableUnder288)

/-- Sufficient local test: fixing applicableUnder288 = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem activePoliticsBar_blocked (cleric : Bool) (activePartyOrUnionLeadership : Bool) (competentJudgmentNecessity : Bool) :
    activePoliticsBar cleric activePartyOrUnionLeadership competentJudgmentNecessity false = false := by
  cases cleric <;> cases activePartyOrUnionLeadership <;> cases competentJudgmentNecessity <;> decide

/-- [p1] Not displaced by permanent-diaconate exemption in c.288. -/
def justPeacePromotionDuty (cleric : Bool) : Bool :=
  cleric

end CanonLaw.BookII.Canon287
