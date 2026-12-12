import Std

namespace CanonLaw.BookIII.Canon787

/- Canon 787: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib3-cann781-792_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §2: no coercion; sacramental requirements additional. -/
def baptismPreparationGate (judgedPrepared : Bool) (freelyRequestsBaptism : Bool) : Bool :=
  (judgedPrepared && freelyRequestsBaptism)

/-- Sufficient local test: fixing freelyRequestsBaptism = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem baptismPreparationGate_blocked (judgedPrepared : Bool) :
    baptismPreparationGate judgedPrepared false = false := by
  cases judgedPrepared <;> decide

/-- [p1] Sincere dialogue by life and speech adapted to disposition and culture. -/
def missionDialogueDuty (missionary : Bool) (nonChristianInterlocutor : Bool) : Bool :=
  (missionary && nonChristianInterlocutor)

/-- Sufficient local test: fixing nonChristianInterlocutor = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem missionDialogueDuty_blocked (missionary : Bool) :
    missionDialogueDuty missionary false = false := by
  cases missionary <;> decide

/-- [p2] Teach ready hearers before freely sought baptism. -/
def preparedHearerInstructionDuty (missionary : Bool) (hearerJudgedReady : Bool) : Bool :=
  (missionary && hearerJudgedReady)

/-- Sufficient local test: fixing hearerJudgedReady = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem preparedHearerInstructionDuty_blocked (missionary : Bool) :
    preparedHearerInstructionDuty missionary false = false := by
  cases missionary <;> decide

end CanonLaw.BookIII.Canon787
