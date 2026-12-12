import Std

namespace CanonLaw.BookII.Canon226

/- Canon 226: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann208-329_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: parents' education duty/right; Christian education obligation for Christian parents. -/
def parentEducationDuty (parent : Bool) : Bool :=
  parent

/-- §1: special duty arising from marital vocation. -/
def maritalFamilyDuty (maritalState : Bool) (vocationRelevant : Bool) : Bool :=
  (maritalState && vocationRelevant)

/-- Sufficient local test: fixing vocationRelevant = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem maritalFamilyDuty_blocked (maritalState : Bool) :
    maritalFamilyDuty maritalState false = false := by
  cases maritalState <;> decide

/-- §2: Christian education specifically; general parental duty/right separate. -/
def christianChildEducationDuty (christianParent : Bool) : Bool :=
  christianParent

/-- [p2] Parental right not reducible to obligation. -/
def parentEducationRight (parent : Bool) : Bool :=
  parent

end CanonLaw.BookII.Canon226
