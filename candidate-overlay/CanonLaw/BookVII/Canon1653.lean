import Std

namespace CanonLaw.BookVII.Canon1653

/- Canon 1653: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: ordinary execution authority personally or through another. -/
def ordinaryExecutionCompetence (diocesanBishopOfFirstInstance : Bool) (noContraryParticularLaw : Bool) : Bool :=
  (diocesanBishopOfFirstInstance && noContraryParticularLaw)

/-- Sufficient local test: fixing noContraryParticularLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryExecutionCompetence_blocked (diocesanBishopOfFirstInstance : Bool) :
    ordinaryExecutionCompetence diocesanBishopOfFirstInstance false = false := by
  cases diocesanBishopOfFirstInstance <;> decide

/-- p2: Fallback executor on request or ex officio. -/
def substituteSentenceExecutor (firstGradeBishopRefusesOrNeglects : Bool) (competentAppellateSupervisingAuthority : Bool) : Bool :=
  (firstGradeBishopRefusesOrNeglects && competentAppellateSupervisingAuthority)

/-- Sufficient local test: fixing competentAppellateSupervisingAuthority = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem substituteSentenceExecutor_blocked (firstGradeBishopRefusesOrNeglects : Bool) :
    substituteSentenceExecutor firstGradeBishopRefusesOrNeglects false = false := by
  cases firstGradeBishopRefusesOrNeglects <;> decide

/-- p3: Competence in religious tribunals. -/
def religiousSentenceExecutor (religiousCase : Bool) (superiorRenderedOrDelegated : Bool) : Bool :=
  (religiousCase && superiorRenderedOrDelegated)

/-- Sufficient local test: fixing superiorRenderedOrDelegated = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem religiousSentenceExecutor_blocked (religiousCase : Bool) :
    religiousSentenceExecutor religiousCase false = false := by
  cases religiousCase <;> decide

end CanonLaw.BookVII.Canon1653
