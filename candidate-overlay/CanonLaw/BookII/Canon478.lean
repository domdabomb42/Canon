import Std

namespace CanonLaw.BookII.Canon478

/- Canon 478: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: age and order; other qualifications separate. -/
def vicarAgeGate (priest : Bool) (age : Nat) : Bool :=
  (priest && (decide (age ≥ 30)))

/-- §2: prohibition of appointment; degree supplied. -/
def kinshipExclusion (bloodRelative : Bool) (degree : Nat) : Bool :=
  (bloodRelative && (decide (degree ≤ 4)))

/-- [p2] Incompatible offices; not based on kinship. -/
def penitentiaryVicarIncompatibility (vicarGeneralOrEpiscopal : Bool) (canonPenitentiary : Bool) : Bool :=
  (vicarGeneralOrEpiscopal && canonPenitentiary)

/-- Sufficient local test: fixing canonPenitentiary = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penitentiaryVicarIncompatibility_blocked (vicarGeneralOrEpiscopal : Bool) :
    penitentiaryVicarIncompatibility vicarGeneralOrEpiscopal false = false := by
  cases vicarGeneralOrEpiscopal <;> decide

end CanonLaw.BookII.Canon478
