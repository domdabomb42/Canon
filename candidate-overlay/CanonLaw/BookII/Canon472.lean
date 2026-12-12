import Std

namespace CanonLaw.BookII.Canon472

/- Canon 472: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Book VII rather than administrative provisions for judicial matters. -/
def proceduralBookApplies (curialMatter : Bool) (exerciseOfJudicialPower : Bool) : Bool :=
  (curialMatter && exerciseOfJudicialPower)

/-- Sufficient local test: fixing exerciseOfJudicialPower = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem proceduralBookApplies_blocked (curialMatter : Bool) :
    proceduralBookApplies curialMatter false = false := by
  cases curialMatter <;> decide

/-- Administrative matters follow relevant curial provisions rather than universal substitution of procedural book. -/
def administrativeNormsApply (curialMatter : Bool) (diocesanAdministration : Bool) : Bool :=
  (curialMatter && diocesanAdministration)

/-- Sufficient local test: fixing diocesanAdministration = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem administrativeNormsApply_blocked (curialMatter : Bool) :
    administrativeNormsApply curialMatter false = false := by
  cases curialMatter <;> decide

end CanonLaw.BookII.Canon472
