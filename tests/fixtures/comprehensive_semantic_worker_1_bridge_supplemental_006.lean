import CanonLaw.Stage4.ExecutivePrescriptObservance

open CanonLaw.Stage4.ExecutivePrescriptObservance in
theorem worker1_c135p4_supply_matches_jurisdiction
    (c : ExecutiveObservanceCase) (relevant : ObservanceDutyByCanon135p4 c .c144)
    (compliance : ObservanceCompliesByCanon135p4 c) :
    ∃ supply, supply.jurisdiction = c.jurisdiction ∧
      CanonLaw.Stage4.SuppliedExecutivePower.ExecutivePowerSuppliedByCanon144p1 supply c.supplyForum := by
  obtain ⟨supply,selected,supplied⟩ := supplied_power_observance_requires_same_forum c relevant compliance
  exact ⟨supply,(c.supplyMatches supply selected).2.2.2,supplied⟩
#print axioms worker1_c135p4_supply_matches_jurisdiction
