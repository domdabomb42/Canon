import Std

namespace CanonLaw.BookII.Canon290

/- Canon 290: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Three grounds of state loss; valid ordination itself never becomes invalid. -/
def lossClericalStateGround (declarationOfInvalidOrdination : Bool) (lawfulDismissal : Bool) (apostolicRescript : Bool) : Bool :=
  (declarationOfInvalidOrdination || lawfulDismissal || apostolicRescript)

/-- Sufficient local test: fixing apostolicRescript = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem lossClericalStateGround_sufficient (declarationOfInvalidOrdination : Bool) (lawfulDismissal : Bool) :
    lossClericalStateGround declarationOfInvalidOrdination lawfulDismissal true = true := by
  cases declarationOfInvalidOrdination <;> cases lawfulDismissal <;> decide

/-- [main] No subsequent invalidation of valid ordination; declaration of original invalidity is distinct. -/
def ordinationPermanence (validlyOrdained : Bool) : Bool :=
  validlyOrdained

/-- [main] First loss route, not retroactive invalidation of valid orders. -/
def invalidityDeclarationLossRoute (judicialSentenceOrAdministrativeDecree : Bool) (declaresOrdersInvalid : Bool) : Bool :=
  (judicialSentenceOrAdministrativeDecree && declaresOrdersInvalid)

/-- Sufficient local test: fixing declaresOrdersInvalid = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem invalidityDeclarationLossRoute_blocked (judicialSentenceOrAdministrativeDecree : Bool) :
    invalidityDeclarationLossRoute judicialSentenceOrAdministrativeDecree false = false := by
  cases judicialSentenceOrAdministrativeDecree <;> decide

/-- [main] Second loss route. -/
def dismissalLossRoute (dismissalPenalty : Bool) (legitimatelyImposed : Bool) : Bool :=
  (dismissalPenalty && legitimatelyImposed)

/-- Sufficient local test: fixing legitimatelyImposed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem dismissalLossRoute_blocked (dismissalPenalty : Bool) :
    dismissalLossRoute dismissalPenalty false = false := by
  cases dismissalPenalty <;> decide

/-- [main] Third route; classify rank consistently; most grave entails grave if comparing. -/
def rescriptLossRoute (apostolicRescript : Bool) (deacon : Bool) (priest : Bool) (graveCause : Bool) (mostGraveCause : Bool) : Bool :=
  (apostolicRescript && ((deacon && graveCause) || (priest && mostGraveCause)))

/-- Sufficient local test: fixing apostolicRescript = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rescriptLossRoute_blocked (deacon : Bool) (priest : Bool) (graveCause : Bool) (mostGraveCause : Bool) :
    rescriptLossRoute false deacon priest graveCause mostGraveCause = false := by
  cases deacon <;> cases priest <;> cases graveCause <;> cases mostGraveCause <;> decide

/-- Sufficient local test: fixing apostolicRescript = true, priest = true, mostGraveCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem rescriptLossRoute_sufficient (deacon : Bool) (graveCause : Bool) :
    rescriptLossRoute true deacon true graveCause true = true := by
  cases deacon <;> cases graveCause <;> decide

end CanonLaw.BookII.Canon290
