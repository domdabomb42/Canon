import Std

namespace CanonLaw.BookI.Canon174

/- Canon 174: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberI_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib1-cann145-196_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §1: compromise route; other formalities and constraints separate. -/
def compromiseGate (lawAllows : Bool) (unanimousWrittenConsent : Bool) (suitableDelegates : Bool) : Bool :=
  (lawAllows && unanimousWrittenConsent && suitableDelegates)

/-- Sufficient local test: fixing suitableDelegates = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem compromiseGate_blocked (lawAllows : Bool) (unanimousWrittenConsent : Bool) :
    compromiseGate lawAllows unanimousWrittenConsent false = false := by
  cases lawAllows <;> cases unanimousWrittenConsent <;> decide

/-- §2: special ordination validity requirement. -/
def clericalCompromiseInvalidity (clericsOnly : Bool) (delegatesOrdained : Bool) : Bool :=
  (clericsOnly && (!delegatesOrdained))

/-- Sufficient local test: fixing delegatesOrdained = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem clericalCompromiseInvalidity_blocked (clericsOnly : Bool) :
    clericalCompromiseInvalidity clericsOnly true = false := by
  cases clericsOnly <;> decide

/-- §3: applicable election law and lawful compromise conditions required for validity. -/
def compromiseConditionsGate (compromise : Bool) (allElectionRulesObserved : Bool) (allLawfulConditionsMet : Bool) : Bool :=
  (compromise && allElectionRulesObserved && allLawfulConditionsMet)

/-- Sufficient local test: fixing allLawfulConditionsMet = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem compromiseConditionsGate_blocked (compromise : Bool) (allElectionRulesObserved : Bool) :
    compromiseConditionsGate compromise allElectionRulesObserved false = false := by
  cases compromise <;> cases allElectionRulesObserved <;> decide

/-- §3: unlawful compromise condition treated as absent. -/
def unlawfulConditionDisregarded (compromiseCondition : Bool) (contraryLaw : Bool) : Bool :=
  (compromiseCondition && contraryLaw)

/-- Sufficient local test: fixing contraryLaw = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unlawfulConditionDisregarded_blocked (compromiseCondition : Bool) :
    unlawfulConditionDisregarded compromiseCondition false = false := by
  cases compromiseCondition <;> decide

end CanonLaw.BookI.Canon174
