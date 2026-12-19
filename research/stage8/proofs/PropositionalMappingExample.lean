import CanonLaw.Stage4.PeopleOfGod

theorem stage8_faithful_mission_mapping
    (c : CanonLaw.Stage4.PeopleOfGod.MissionOfFaithful)
    (p0 p1 p2 p3 p4 p5 : Prop)
    (h0 : p0 ↔ CanonLaw.Stage4.BaptismalPersonhood.ConstitutedPersonByCanon96 c.baptismalPerson)
    (h1 : p1 ↔ c.priestlyFunction)
    (h2 : p2 ↔ c.propheticFunction)
    (h3 : p3 ↔ c.royalFunction)
    (h4 : p4 ↔ c.conditionProperToPerson)
    (h5 : p5 ↔ c.calledToChurchMission) :
    CanonLaw.Stage4.PeopleOfGod.FaithfulMissionByCanon204 c ↔
      p0 ∧ (p1 ∧ p2 ∧ p3) ∧ p4 ∧ p5 := by
  unfold CanonLaw.Stage4.PeopleOfGod.FaithfulMissionByCanon204
  simp only [h0, h1, h2, h3, h4, h5]
