import Std

namespace CanonLaw.BookIV.Canon984

/- Canon 984: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann959-997_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: confession knowledge cannot be used for external governance. -/
def governanceUseProhibition (authority : Bool) (acquiredConfessionKnowledge : Bool) (externalGovernance : Bool) : Bool :=
  (authority && acquiredConfessionKnowledge && externalGovernance)

/-- Sufficient local test: fixing externalGovernance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem governanceUseProhibition_blocked (authority : Bool) (acquiredConfessionKnowledge : Bool) :
    governanceUseProhibition authority acquiredConfessionKnowledge false = false := by
  cases authority <;> cases acquiredConfessionKnowledge <;> decide

/-- p1: Prohibition irrespective of revelation risk. -/
def detrimentalKnowledgeUseBar (confessor : Bool) (usesConfessionKnowledge : Bool) (toPenitentDetriment : Bool) : Bool :=
  (confessor && usesConfessionKnowledge && toPenitentDetriment)

/-- Sufficient local test: fixing toPenitentDetriment = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem detrimentalKnowledgeUseBar_blocked (confessor : Bool) (usesConfessionKnowledge : Bool) :
    detrimentalKnowledgeUseBar confessor usesConfessionKnowledge false = false := by
  cases confessor <;> cases usesConfessionKnowledge <;> decide

end CanonLaw.BookIV.Canon984
