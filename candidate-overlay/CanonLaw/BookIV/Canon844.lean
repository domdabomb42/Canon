import Std

namespace CanonLaw.BookIV.Canon844

/- Canon 844: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberIV_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib4-cann834-878_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: local gate for penance Eucharist anointing, including assimilated churches by competent judgment separately. -/
def nonCatholicReceptionGate (easternChurchMember : Bool) (ownRequest : Bool) (properlyDisposed : Bool) : Bool :=
  (easternChurchMember && ownRequest && properlyDisposed)

/-- Sufficient local test: fixing properlyDisposed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem nonCatholicReceptionGate_blocked (easternChurchMember : Bool) (ownRequest : Bool) :
    nonCatholicReceptionGate easternChurchMember ownRequest false = false := by
  cases easternChurchMember <;> cases ownRequest <;> decide

/-- §1: ordinary route only; §§2–4 and 861 §2 remain exceptions. -/
def ordinaryCatholicExchangeGate (catholicMinister : Bool) (catholicRecipient : Bool) : Bool :=
  (catholicMinister && catholicRecipient)

/-- Sufficient local test: fixing catholicRecipient = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem ordinaryCatholicExchangeGate_blocked (catholicMinister : Bool) :
    ordinaryCatholicExchangeGate catholicMinister false = false := by
  cases catholicMinister <;> decide

/-- §2: recipient-side route; specific sacraments only. -/
def catholicReceivesFromOtherGate (specifiedSacrament : Bool) (necessityOrTrueSpiritualBenefit : Bool) (dangerOfErrorAndIndifferentismAvoided : Bool) (catholicMinisterPhysicallyOrMorallyUnavailable : Bool) (otherChurchSacramentValid : Bool) : Bool :=
  (specifiedSacrament && necessityOrTrueSpiritualBenefit && dangerOfErrorAndIndifferentismAvoided && catholicMinisterPhysicallyOrMorallyUnavailable && otherChurchSacramentValid)

/-- Sufficient local test: fixing otherChurchSacramentValid = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem catholicReceivesFromOtherGate_blocked (specifiedSacrament : Bool) (necessityOrTrueSpiritualBenefit : Bool) (dangerOfErrorAndIndifferentismAvoided : Bool) (catholicMinisterPhysicallyOrMorallyUnavailable : Bool) :
    catholicReceivesFromOtherGate specifiedSacrament necessityOrTrueSpiritualBenefit dangerOfErrorAndIndifferentismAvoided catholicMinisterPhysicallyOrMorallyUnavailable false = false := by
  cases specifiedSacrament <;> cases necessityOrTrueSpiritualBenefit <;> cases dangerOfErrorAndIndifferentismAvoided <;> cases catholicMinisterPhysicallyOrMorallyUnavailable <;> decide

/-- §3: includes both Eastern and assimilated churches. -/
def easternOrAssimilatedExchangeGate (specifiedSacrament : Bool) (catholicMinister : Bool) (easternNonFullCommunion : Bool) (assimilatedByApostolicSee : Bool) (ownRequest : Bool) (properlyDisposed : Bool) : Bool :=
  (specifiedSacrament && catholicMinister && (easternNonFullCommunion || assimilatedByApostolicSee) && ownRequest && properlyDisposed)

/-- Sufficient local test: fixing properlyDisposed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem easternOrAssimilatedExchangeGate_blocked (specifiedSacrament : Bool) (catholicMinister : Bool) (easternNonFullCommunion : Bool) (assimilatedByApostolicSee : Bool) (ownRequest : Bool) :
    easternOrAssimilatedExchangeGate specifiedSacrament catholicMinister easternNonFullCommunion assimilatedByApostolicSee ownRequest false = false := by
  cases specifiedSacrament <;> cases catholicMinister <;> cases easternNonFullCommunion <;> cases assimilatedByApostolicSee <;> cases ownRequest <;> decide

/-- §4: all conditions necessary for this exceptional route; neither emergency nor request alone suffices. -/
def otherChristianExchangeGate (specifiedSacrament : Bool) (catholicMinister : Bool) (otherNonFullCommunionChristian : Bool) (deathDanger : Bool) (graveNeedJudgedByBishopOrConference : Bool) (ownMinisterUnavailable : Bool) (ownRequest : Bool) (catholicFaithOnSacrament : Bool) (properlyDisposed : Bool) : Bool :=
  (specifiedSacrament && catholicMinister && otherNonFullCommunionChristian && (deathDanger || graveNeedJudgedByBishopOrConference) && ownMinisterUnavailable && ownRequest && catholicFaithOnSacrament && properlyDisposed)

/-- Sufficient local test: fixing properlyDisposed = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem otherChristianExchangeGate_blocked (specifiedSacrament : Bool) (catholicMinister : Bool) (otherNonFullCommunionChristian : Bool) (deathDanger : Bool) (graveNeedJudgedByBishopOrConference : Bool) (ownMinisterUnavailable : Bool) (ownRequest : Bool) (catholicFaithOnSacrament : Bool) :
    otherChristianExchangeGate specifiedSacrament catholicMinister otherNonFullCommunionChristian deathDanger graveNeedJudgedByBishopOrConference ownMinisterUnavailable ownRequest catholicFaithOnSacrament false = false := by
  cases specifiedSacrament <;> cases catholicMinister <;> cases otherNonFullCommunionChristian <;> cases deathDanger <;> cases graveNeedJudgedByBishopOrConference <;> cases ownMinisterUnavailable <;> cases ownRequest <;> cases catholicFaithOnSacrament <;> decide

/-- §5: prior consultation prerequisite, not consent. -/
def generalNormConsultationBar (normForExceptionalSharing : Bool) (bishopOrConference : Bool) (consultedCompetentOtherChurchAuthority : Bool) : Bool :=
  (normForExceptionalSharing && bishopOrConference && (!consultedCompetentOtherChurchAuthority))

/-- Sufficient local test: fixing consultedCompetentOtherChurchAuthority = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem generalNormConsultationBar_blocked (normForExceptionalSharing : Bool) (bishopOrConference : Bool) :
    generalNormConsultationBar normForExceptionalSharing bishopOrConference true = false := by
  cases normForExceptionalSharing <;> cases bishopOrConference <;> decide

end CanonLaw.BookIV.Canon844
