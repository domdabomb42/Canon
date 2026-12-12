import Std

namespace CanonLaw.BookIV.Canon849

/- Canon 849: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

-- Legacy candidate retained for compatibility; see review/iv-vii-legacy-candidate-exclusions.json.
/-- Necessary matter and form, not sufficient for every validity question. -/
def baptismMatterFormGate (trueWater : Bool) (properVerbalForm : Bool) : Bool :=
  (trueWater && properVerbalForm)

/-- Sufficient local test: fixing properVerbalForm = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem baptismMatterFormGate_blocked (trueWater : Bool) :
    baptismMatterFormGate trueWater false = false := by
  cases trueWater <;> decide

/-- Necessary material/formal conditions; effects and necessity by desire in typed review. -/
def baptismWashingMatterFormGate (washing : Bool) (trueWater : Bool) (properVerbalForm : Bool) : Bool :=
  (washing && trueWater && properVerbalForm)

/-- Sufficient local test: fixing properVerbalForm = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem baptismWashingMatterFormGate_blocked (washing : Bool) (trueWater : Bool) :
    baptismWashingMatterFormGate washing trueWater false = false := by
  cases washing <;> cases trueWater <;> decide

/-- Normative doctrinal consequence: indelible baptismal character, not empirically verified by model. -/
def baptismCharacterConsequence (validBaptism : Bool) : Bool :=
  validBaptism

/-- Baptism frees from sins according to the stated doctrine; no judgment on actual salvation. -/
def baptismRemissionConsequence (validBaptism : Bool) : Bool :=
  validBaptism

/-- Rebirth as child of God and configuration/incorporation into Christ and Church. -/
def baptismRebirthAndIncorporationConsequence (validBaptism : Bool) : Bool :=
  validBaptism

/-- Classifies the two ways the stated baptismal necessity is addressed; not a sufficient test of salvation or substitute for actual sacrament under 842. -/
def baptismSalvificNecessityDescription (actualBaptism : Bool) (baptismInDesire : Bool) : Bool :=
  (actualBaptism || baptismInDesire)

/-- Sufficient local test: fixing baptismInDesire = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem baptismSalvificNecessityDescription_sufficient (actualBaptism : Bool) :
    baptismSalvificNecessityDescription actualBaptism true = true := by
  cases actualBaptism <;> decide

end CanonLaw.BookIV.Canon849
