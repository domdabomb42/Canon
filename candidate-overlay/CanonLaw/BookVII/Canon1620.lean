import Std

namespace CanonLaw.BookVII.Canon1620

/- Canon 1620: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib7-cann1501-1670_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- Item 7: irremediable nullity ground. -/
def defenseDenialIrremediableNullity (rightOfDefenseDenied : Bool) : Bool :=
  rightOfDefenseDenied

/-- Item 1: irremediable nullity ground. -/
def absoluteIncompetenceIrremediableNullity (absolutelyIncompetentJudge : Bool) : Bool :=
  absolutelyIncompetentJudge

/-- maini2: Irremediable nullity ground. -/
def lackJudicialPowerNullity (lacksPowerInTribunal : Bool) : Bool :=
  lacksPowerInTribunal

/-- maini3: Irremediable nullity ground. -/
def coercedJudgeNullity (judgeCoercedByForceOrGraveFear : Bool) : Bool :=
  judgeCoercedByForceOrGraveFear

/-- maini4: Either ground suffices. -/
def noPetitionOrRespondentNullity (noJudicialPetition : Bool) (noRespondent : Bool) : Bool :=
  (noJudicialPetition || noRespondent)

/-- Sufficient local test: fixing noRespondent = true forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem noPetitionOrRespondentNullity_sufficient (noJudicialPetition : Bool) :
    noPetitionOrRespondentNullity noJudicialPetition true = true := by
  cases noJudicialPetition <;> decide

/-- maini5: Irremediable nullity ground. -/
def partyStandingNullity (atLeastOnePartyLacksStanding : Bool) : Bool :=
  atLeastOnePartyLacksStanding

/-- maini6: Irremediable nullity ground. -/
def unauthorizedRepresentationNullity (actedForAnother : Bool) (noLegitimateMandate : Bool) : Bool :=
  (actedForAnother && noLegitimateMandate)

/-- Sufficient local test: fixing noLegitimateMandate = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem unauthorizedRepresentationNullity_blocked (actedForAnother : Bool) :
    unauthorizedRepresentationNullity actedForAnother false = false := by
  cases actedForAnother <;> decide

/-- maini8: Irremediable nullity ground. -/
def noControversyDecisionNullity (noDecisionEvenPartially : Bool) : Bool :=
  noDecisionEvenPartially

end CanonLaw.BookVII.Canon1620
