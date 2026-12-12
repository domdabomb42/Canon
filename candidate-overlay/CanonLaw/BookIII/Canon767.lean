import Std

namespace CanonLaw.BookIII.Canon767

/- Canon 767: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann756-780_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: reservation. -/
def homilyMinisterGate (priestOrDeacon : Bool) : Bool :=
  priestOrDeacon

/-- §2: omission only for grave cause. -/
def homilyDuty (massWithCongregation : Bool) (sundayOrHolyDay : Bool) (graveCause : Bool) : Bool :=
  (massWithCongregation && sundayOrHolyDay && (!graveCause))

/-- Sufficient local test: fixing graveCause = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem homilyDuty_blocked (massWithCongregation : Bool) (sundayOrHolyDay : Bool) :
    homilyDuty massWithCongregation sundayOrHolyDay true = false := by
  cases massWithCongregation <;> cases sundayOrHolyDay <;> decide

/-- [p1] Explain faith and Christian life from sacred text during liturgical year. -/
def homilyContentDuty (liturgicalHomily : Bool) : Bool :=
  liturgicalHomily

/-- [p3] Recommendation, not the Sunday obligation; especially privileged seasons and occasions. -/
def weekdayHomilyRecommended (weekdayMass : Bool) (sufficientAssembly : Bool) : Bool :=
  (weekdayMass && sufficientAssembly)

/-- Sufficient local test: fixing sufficientAssembly = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem weekdayHomilyRecommended_blocked (weekdayMass : Bool) :
    weekdayHomilyRecommended weekdayMass false = false := by
  cases weekdayMass <;> decide

/-- [p4] Ensure homily provisions observed. -/
def homilyOversightDuty (pastorOrRector : Bool) (churchEntrusted : Bool) : Bool :=
  (pastorOrRector && churchEntrusted)

/-- Sufficient local test: fixing churchEntrusted = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem homilyOversightDuty_blocked (pastorOrRector : Bool) :
    homilyOversightDuty pastorOrRector false = false := by
  cases pastorOrRector <;> decide

end CanonLaw.BookIII.Canon767
