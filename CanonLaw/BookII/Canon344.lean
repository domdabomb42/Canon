import Std

namespace CanonLaw.BookII.Canon344

/- Canon 344: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann330-367_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Papal competence to determine synod agenda. -/
def agendaCompetence (romanPontiff : Bool) : Bool :=
  romanPontiff

/-- [main] Ratify elections, designate and appoint other members. -/
def synodMemberElectionRatificationCompetence (romanPontiff : Bool) : Bool :=
  romanPontiff

/-- [main] Convoke, locate, preside, conclude, transfer, suspend or dissolve. -/
def synodLifecycleCompetence (romanPontiff : Bool) : Bool :=
  romanPontiff

/-- [maini1] Papal competence to convoke the synod and designate its location. -/
def synodConvocationAndLocationCompetence (romanPontiff : Bool) : Bool :=
  romanPontiff

/-- [maini3] Papal competence to determine questions for treatment. -/
def synodQuestionSelectionCompetence (romanPontiff : Bool) : Bool :=
  romanPontiff

/-- [maini3] Procedural requirements for determining questions. -/
def synodQuestionSelectionProcedureGate (timely : Bool) (beforeCelebration : Bool) (specialLawObserved : Bool) : Bool :=
  (timely && beforeCelebration && specialLawObserved)

/- Sufficient local test: fixing specialLawObserved = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem synodQuestionSelectionProcedureGate_blocked (timely : Bool) (beforeCelebration : Bool) :
    synodQuestionSelectionProcedureGate timely beforeCelebration false = false := by
  cases timely <;> cases beforeCelebration <;> decide

/-- [maini5] Papal competence to preside personally or through others. -/
def synodPresidingCompetence (romanPontiff : Bool) : Bool :=
  romanPontiff

/-- [maini6] Papal competence to conclude transfer suspend or dissolve the synod. -/
def synodTerminationAndTransferCompetence (romanPontiff : Bool) : Bool :=
  romanPontiff

end CanonLaw.BookII.Canon344
