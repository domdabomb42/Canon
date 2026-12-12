import Std

namespace CanonLaw.BookVII.Canon1699

/- Canon 1699: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1671-1716_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: competent bishop arranges instruction. -/
def instructionDuty (bishopOfPetitionerDomicileOrQuasi : Bool) (wellFoundedPetition : Bool) : Bool :=
  (bishopOfPetitionerDomicileOrQuasi && wellFoundedPetition)

/-- Sufficient local test: fixing wellFoundedPetition = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem instructionDuty_blocked (bishopOfPetitionerDomicileOrQuasi : Bool) :
    instructionDuty bishopOfPetitionerDomicileOrQuasi false = false := by
  cases bishopOfPetitionerDomicileOrQuasi <;> decide

/-- p2: Bishop consults Apostolic See. -/
def specialDifficultyConsultationDuty (specialJuridicOrMoralDifficulty : Bool) : Bool :=
  specialJuridicOrMoralDifficulty

/-- p3: Recourse to Apostolic See. -/
def rejectedDispensationPetitionRecourse (bishopRejectedLibellus : Bool) : Bool :=
  bishopRejectedLibellus

/-- Competent to accept petition, duty to instruct if well founded. -/
def competentNonconsummationPetitionRecipient (bishopOfPetitionerDomicileOrQuasi : Bool) : Bool :=
  bishopOfPetitionerDomicileOrQuasi

end CanonLaw.BookVII.Canon1699
