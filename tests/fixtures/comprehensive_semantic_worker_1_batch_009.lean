import CanonLaw.Stage4.FaithfulRights


-- CIC:220:main@archive-be259afe3e25

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c220_actual_illegitimate_reputational_harm_violation
    (c : ReputationAndPrivacy)
    (person : c.recognizedPersonAt c.person c.actionAt)
    (reputation : c.goodReputationBeforeAction c.person c.action c.actionAt)
    (illegitimate : c.reputationalHarmIllegitimate c.action c.actor c.person c.actionAt)
    (actual : c.facts.facts.eventOccurred c.action c.actionAt)
    (timely : c.actionAt.tick <= c.assessedAt.tick)
    (harm : c.harmsReputation c.action c.actor c.person) :
    And (GoodReputationProtectionByCanon220 c) (ActualReputationalViolationByCanon220 c) :=
  ⟨⟨person, reputation⟩, illegitimate_reputational_harm_is_excluded c ⟨person, reputation⟩ illegitimate, ⟨actual, timely⟩, harm⟩
#print axioms worker1_c220_actual_illegitimate_reputational_harm_violation

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c220_privacy_protection_independent_of_reputation
    (c : ReputationAndPrivacy)
    (person : c.recognizedPersonAt c.person c.actionAt)
    (_noReputation : Not (c.goodReputationBeforeAction c.person c.action c.actionAt))
    (actual : c.facts.facts.eventOccurred c.action c.actionAt)
    (timely : c.actionAt.tick <= c.assessedAt.tick)
    (injury : c.injuresPrivacyProtectionRight c.action c.actor c.person c.actionAt) :
    And (PrivacyRightByCanon220 c) (ActualPrivacyViolationByCanon220 c) :=
  ⟨person, person, ⟨actual, timely⟩, injury⟩
#print axioms worker1_c220_privacy_protection_independent_of_reputation

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c220_harm_without_illegitimacy_not_proven_violation
    (c : ReputationAndPrivacy)
    (protection : GoodReputationProtectionByCanon220 c)
    (actual : ActualActionByCanon220 c)
    (_harm : c.harmsReputation c.action c.actor c.person)
    (noIllegitimacy : Not (c.reputationalHarmIllegitimate c.action c.actor c.person c.actionAt)) :
    And (GoodReputationProtectionByCanon220 c) (Not (ActualReputationalViolationByCanon220 c)) :=
  ⟨protection, fun h => noIllegitimacy h.1.2⟩
#print axioms worker1_c220_harm_without_illegitimacy_not_proven_violation

open CanonLaw.Stage4.FaithfulRights in
 theorem worker1_c220_future_action_not_actual_violation
    (c : ReputationAndPrivacy) (future : c.assessedAt.tick < c.actionAt.tick) :
    And (Not (ActualReputationalViolationByCanon220 c)) (Not (ActualPrivacyViolationByCanon220 c)) :=
  ⟨fun h => Nat.not_lt_of_ge h.2.1.2 future, fun h => Nat.not_lt_of_ge h.2.1.2 future⟩
#print axioms worker1_c220_future_action_not_actual_violation
