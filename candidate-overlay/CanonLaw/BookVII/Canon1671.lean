import Std

namespace CanonLaw.BookVII.Canon1671

/- Canon 1671: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ecclesiastical judicial competence over marriages of baptized persons. -/
def baptizedMarriageForum (marriageOfBaptized : Bool) : Bool :=
  marriageOfBaptized

/-- §2: limited exception to civil forum for merely civil effects. -/
def civilEffectException (merelyCivilEffects : Bool) (particularLawAllows : Bool) (incidentalOrAccessory : Bool) : Bool :=
  (merelyCivilEffects && particularLawAllows && incidentalOrAccessory)

/-- Sufficient local test: fixing incidentalOrAccessory = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem civilEffectException_blocked (merelyCivilEffects : Bool) (particularLawAllows : Bool) :
    civilEffectException merelyCivilEffects particularLawAllows false = false := by
  cases merelyCivilEffects <;> cases particularLawAllows <;> decide

end CanonLaw.BookVII.Canon1671
