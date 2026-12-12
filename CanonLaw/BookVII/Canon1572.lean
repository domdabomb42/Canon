import Std

namespace CanonLaw.BookVII.Canon1572

/- Canon 1572: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Judge considers source, reputation, consistency and corroboration. -/
def testimonySourceEvaluationDuty (evaluatingWitnessTestimony : Bool) : Bool :=
  evaluatingWitnessTestimony

/-- maini1: Consider status and reputation. -/
def witnessReputationEvaluationDuty (evaluatingWitness : Bool) : Bool :=
  evaluatingWitness

/-- maini2: Distinguish direct perception from hearsay. -/
def witnessKnowledgeSourceEvaluationDuty (evaluatingWitness : Bool) : Bool :=
  evaluatingWitness

/-- maini3: Consider reliability and consistency. -/
def witnessConsistencyEvaluationDuty (evaluatingWitness : Bool) : Bool :=
  evaluatingWitness

/-- maini4: Consider co-witnesses and other proof. -/
def witnessCorroborationEvaluationDuty (evaluatingWitness : Bool) : Bool :=
  evaluatingWitness

end CanonLaw.BookVII.Canon1572
