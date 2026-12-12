import Std

namespace CanonLaw.BookV.Canon1276

/- Canon 1276: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib5-cann1254-1310_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: oversight of goods administration. -/
def ordinaryVigilanceDuty (publicJuridicPersonSubject : Bool) : Bool :=
  publicJuridicPersonSubject

/-- §2: instruction authority limited by law and existing rights. -/
def ordinaryInstructionCompetence (ordinary : Bool) (withinUniversalAndParticularLaw : Bool) (rightsCustomCircumstancesRespected : Bool) : Bool :=
  (ordinary && withinUniversalAndParticularLaw && rightsCustomCircumstancesRespected)

/-- Sufficient local test: fixing rightsCustomCircumstancesRespected = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryInstructionCompetence_blocked (ordinary : Bool) (withinUniversalAndParticularLaw : Bool) :
    ordinaryInstructionCompetence ordinary withinUniversalAndParticularLaw false = false := by
  cases ordinary <;> cases withinUniversalAndParticularLaw <;> decide

end CanonLaw.BookV.Canon1276
