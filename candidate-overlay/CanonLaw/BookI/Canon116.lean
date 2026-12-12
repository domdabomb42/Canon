import Std

namespace CanonLaw.BookI.Canon116

/- Canon 116: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann96-123_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: public personality acquisition routes; public classification supplied separately. -/
def publicPersonalityRoute (byLaw : Bool) (competentExpressDecree : Bool) : Bool :=
  (byLaw || competentExpressDecree)

/-- Sufficient local test: fixing competentExpressDecree = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicPersonalityRoute_sufficient (byLaw : Bool) :
    publicPersonalityRoute byLaw true = true := by
  cases byLaw <;> decide

/-- §2: private personality requires express competent decree. -/
def privatePersonalityRoute (competentExpressDecree : Bool) : Bool :=
  competentExpressDecree

/-- §1: public juridic person classification; other established juridic persons private. -/
def publicClassification (aggregate : Bool) (competentEcclesialConstitution : Bool) (entrustedPublicFunction : Bool) (actsInChurchName : Bool) (withinPurposes : Bool) (accordingToLaw : Bool) : Bool :=
  (aggregate && competentEcclesialConstitution && entrustedPublicFunction && actsInChurchName && withinPurposes && accordingToLaw)

/-- Sufficient local test: fixing accordingToLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicClassification_blocked (aggregate : Bool) (competentEcclesialConstitution : Bool) (entrustedPublicFunction : Bool) (actsInChurchName : Bool) (withinPurposes : Bool) :
    publicClassification aggregate competentEcclesialConstitution entrustedPublicFunction actsInChurchName withinPurposes false = false := by
  cases aggregate <;> cases competentEcclesialConstitution <;> cases entrustedPublicFunction <;> cases actsInChurchName <;> cases withinPurposes <;> decide

end CanonLaw.BookI.Canon116
