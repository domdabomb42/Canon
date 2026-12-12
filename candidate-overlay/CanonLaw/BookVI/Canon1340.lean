import Std

namespace CanonLaw.BookVI.Canon1340

/- Canon 1340: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib6-cann1311-1363_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: no public penance for occult transgression. -/
def publicPenanceBar (occultTransgression : Bool) (publicPenance : Bool) : Bool :=
  (occultTransgression && publicPenance)

/-- Sufficient local test: fixing publicPenance = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem publicPenanceBar_blocked (occultTransgression : Bool) :
    publicPenanceBar occultTransgression false = false := by
  cases occultTransgression <;> decide

/-- Penance as work, not conviction or censure. -/
def externalPenanceWorkCategory (religionWork : Bool) (pietyWork : Bool) (charityWork : Bool) : Bool :=
  (religionWork || pietyWork || charityWork)

/-- Sufficient local test: fixing charityWork = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem externalPenanceWorkCategory_sufficient (religionWork : Bool) (pietyWork : Bool) :
    externalPenanceWorkCategory religionWork pietyWork true = true := by
  cases religionWork <;> cases pietyWork <;> decide

/-- Discretion to add penance. -/
def penanceAddedToRemedyGate (ordinary : Bool) (warningOrCorrection : Bool) (prudentlyAppropriate : Bool) : Bool :=
  (ordinary && warningOrCorrection && prudentlyAppropriate)

/-- Sufficient local test: fixing prudentlyAppropriate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem penanceAddedToRemedyGate_blocked (ordinary : Bool) (warningOrCorrection : Bool) :
    penanceAddedToRemedyGate ordinary warningOrCorrection false = false := by
  cases ordinary <;> cases warningOrCorrection <;> decide

end CanonLaw.BookVI.Canon1340
