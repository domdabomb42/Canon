import Std

namespace CanonLaw.BookII.Canon431

/- Canon 431: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann431-459_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: consultation and exclusive authority gate. -/
def provinceErectionCompetence (supremeAuthority : Bool) (bishopsHeard : Bool) : Bool :=
  (supremeAuthority && bishopsHeard)

/-- Sufficient local test: fixing bishopsHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provinceErectionCompetence_blocked (supremeAuthority : Bool) :
    provinceErectionCompetence supremeAuthority false = false := by
  cases supremeAuthority <;> decide

/-- [p1] Group into territorial ecclesiastical provinces to promote common action. -/
def provinceGroupingDuty (neighboringParticularChurches : Bool) : Bool :=
  neighboringParticularChurches

/-- [p2] General rule against exempt dioceses, not absolute abolition of every exception. -/
def provinceMembershipDefault (particularChurch : Bool) (withinProvince : Bool) (noExceptionalExemption : Bool) : Bool :=
  (particularChurch && withinProvince && noExceptionalExemption)

/-- Sufficient local test: fixing noExceptionalExemption = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem provinceMembershipDefault_blocked (particularChurch : Bool) (withinProvince : Bool) :
    provinceMembershipDefault particularChurch withinProvince false = false := by
  cases particularChurch <;> cases withinProvince <;> decide

end CanonLaw.BookII.Canon431
