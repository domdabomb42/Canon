import CanonLaw.Stage4.PenalLaw
import CanonLaw.Stage4.PiousFoundations

theorem stage8_map_ea5cc38773dddacd
    (c : CanonLaw.Stage4.PenalLaw.MultiplePenaltyRemissionByCanon1359)
    (penalty : Nat)
    (atom_a89983d7297633d6 : Prop)
    (h_atom_a89983d7297633d6 : atom_a89983d7297633d6 ↔ (List.Mem penalty (CanonLaw.Stage4.PenalLaw.MultiplePenaltyRemissionByCanon1359.penaltiesHeld c)))
    (atom_259b14b0699cf212 : Prop)
    (h_atom_259b14b0699cf212 : atom_259b14b0699cf212 ↔ (CanonLaw.Stage4.PenalLaw.MultiplePenaltyRemissionByCanon1359.generalRemissionGranted c = true))
    (atom_1a60a0b9f94532d5 : Prop)
    (h_atom_1a60a0b9f94532d5 : atom_1a60a0b9f94532d5 ↔ (List.Mem penalty
  (CanonLaw.Stage4.PenalLaw.MultiplePenaltyRemissionByCanon1359.penaltiesMaliciouslyOmittedFromPetition c)))
    (atom_3575ebbcb727781a : Prop)
    (h_atom_3575ebbcb727781a : atom_3575ebbcb727781a ↔ (List.Mem penalty (CanonLaw.Stage4.PenalLaw.MultiplePenaltyRemissionByCanon1359.penaltiesExpresslyNamed c)))
    : (@CanonLaw.Stage4.PenalLaw.PenaltyRemittedByCanon1359 c penalty) ↔ ((atom_a89983d7297633d6) ∧ (((atom_259b14b0699cf212) ∧ (¬ (atom_1a60a0b9f94532d5))) ∨ ((¬ (atom_259b14b0699cf212)) ∧ (atom_3575ebbcb727781a)))) := by
  unfold CanonLaw.Stage4.PenalLaw.PenaltyRemittedByCanon1359
  classical
  by_cases stage8_branch_0 : ((CanonLaw.Stage4.PenalLaw.MultiplePenaltyRemissionByCanon1359.generalRemissionGranted c = true)) <;> simp_all

theorem stage8_map_5e36bd1b0f76d7da
    (c : CanonLaw.Stage4.PiousFoundations.FiduciaryOrdinarySelection)
    (atom_45dc7cef56505c8b : Prop)
    (h_atom_45dc7cef56505c8b : atom_45dc7cef56505c8b ↔ (CanonLaw.Stage4.PiousFoundations.FiduciaryOrdinarySelection.entrustedToReligiousOrApostolicLifeMember c))
    (atom_99145452e21b02f5 : Prop)
    (h_atom_99145452e21b02f5 : atom_99145452e21b02f5 ↔ (CanonLaw.Stage4.PiousFoundations.FiduciaryOrdinarySelection.goodsAssignedToPlaceResidentsOrPiousCauses c))
    (atom_8879dbdfd5d0cb70 : Prop)
    (h_atom_8879dbdfd5d0cb70 : atom_8879dbdfd5d0cb70 ↔ (CanonLaw.Stage4.PiousFoundations.FiduciaryOrdinarySelection.selectedOrdinary c =
  CanonLaw.Stage4.PiousFoundations.FiduciaryOrdinarySelection.localOrdinary c))
    (atom_e45d69538973066d : Prop)
    (h_atom_e45d69538973066d : atom_e45d69538973066d ↔ (CanonLaw.Stage4.PiousFoundations.FiduciaryOrdinarySelection.pontificalClericalInstituteOrSociety c))
    (atom_ff1a69fc5af29901 : Prop)
    (h_atom_ff1a69fc5af29901 : atom_ff1a69fc5af29901 ↔ (CanonLaw.Stage4.PiousFoundations.FiduciaryOrdinarySelection.selectedOrdinary c =
  CanonLaw.Stage4.PiousFoundations.FiduciaryOrdinarySelection.majorSuperior c))
    (atom_322421baa99b0468 : Prop)
    (h_atom_322421baa99b0468 : atom_322421baa99b0468 ↔ (CanonLaw.Stage4.PiousFoundations.FiduciaryOrdinarySelection.selectedOrdinary c =
  CanonLaw.Stage4.PiousFoundations.FiduciaryOrdinarySelection.memberOwnOrdinary c))
    : (@CanonLaw.Stage4.PiousFoundations.OrdinaryForFiduciaryGoodsByCanon1302p3 c) ↔ ((atom_45dc7cef56505c8b) → (((atom_99145452e21b02f5) ∧ (atom_8879dbdfd5d0cb70)) ∨ ((¬ (atom_99145452e21b02f5)) ∧ (((atom_e45d69538973066d) ∧ (atom_ff1a69fc5af29901)) ∨ ((¬ (atom_e45d69538973066d)) ∧ (atom_322421baa99b0468)))))) := by
  unfold CanonLaw.Stage4.PiousFoundations.OrdinaryForFiduciaryGoodsByCanon1302p3
  classical
  by_cases stage8_branch_0 : ((CanonLaw.Stage4.PiousFoundations.FiduciaryOrdinarySelection.goodsAssignedToPlaceResidentsOrPiousCauses c)) <;> by_cases stage8_branch_1 : ((CanonLaw.Stage4.PiousFoundations.FiduciaryOrdinarySelection.pontificalClericalInstituteOrSociety c)) <;> simp_all
