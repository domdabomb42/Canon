import Std

namespace CanonLaw.BookIII.Canon784

/- Canon 784: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann781-792_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Missionary designation not restricted to clergy. -/
def missionaryDesignationGate (competentEcclesiasticalSending : Bool) : Bool :=
  competentEcclesiasticalSending

/-- [main] Eligible classes independent of native origin; actual sending separately assessed. -/
def missionaryCandidateClass (secularCleric : Bool) (consecratedMember : Bool) (apostolicSocietyMember : Bool) (layFaithful : Bool) : Bool :=
  (secularCleric || consecratedMember || apostolicSocietyMember || layFaithful)

/-- Sufficient local test: fixing layFaithful = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionaryCandidateClass_sufficient (secularCleric : Bool) (consecratedMember : Bool) (apostolicSocietyMember : Bool) :
    missionaryCandidateClass secularCleric consecratedMember apostolicSocietyMember true = true := by
  cases secularCleric <;> cases consecratedMember <;> cases apostolicSocietyMember <;> decide

end CanonLaw.BookIII.Canon784
