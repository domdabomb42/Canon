import Std

namespace CanonLaw.BookII.Canon652

/- Canon 652: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann607-709_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §5: protected formation time. -/
def unrelatedWorkProhibited (novitiateFormationPeriod : Bool) (unrelatedStudyOrFunction : Bool) : Bool :=
  (novitiateFormationPeriod && unrelatedStudyOrFunction)

/-- Sufficient local test: fixing unrelatedStudyOrFunction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unrelatedWorkProhibited_blocked (novitiateFormationPeriod : Bool) :
    unrelatedWorkProhibited novitiateFormationPeriod false = false := by
  cases novitiateFormationPeriod <;> decide

/-- [p3] Personal cooperation in formation. -/
def noviceActiveCooperationDuty (novice : Bool) : Bool :=
  novice

/-- [p4] Cooperate through example and prayer. -/
def memberNoviceFormationSupportDuty (instituteMember : Bool) : Bool :=
  instituteMember

/-- [p1] Discern and test vocation and form novices. -/
def noviceDirectorDiscernmentDuty (noviceDirectorOrAssistant : Bool) : Bool :=
  noviceDirectorOrAssistant

/-- [p2] Cultivate virtue, prayer, Scripture, liturgy, vows and institute character. -/
def noviceFormationContentDuty (noviceFormation : Bool) : Bool :=
  noviceFormation

/-- [p5] No unrelated studies/functions during formation time. -/
def novitiateTimeProtected (novitiateFormationPeriod : Bool) (unrelatedStudyOrFunction : Bool) : Bool :=
  (novitiateFormationPeriod && unrelatedStudyOrFunction)

/-- Sufficient local test: fixing unrelatedStudyOrFunction = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem novitiateTimeProtected_blocked (novitiateFormationPeriod : Bool) :
    novitiateTimeProtected novitiateFormationPeriod false = false := by
  cases novitiateFormationPeriod <;> decide

end CanonLaw.BookII.Canon652
