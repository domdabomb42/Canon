import CanonLaw.Stage4.CollegialVoting
import CanonLaw.BookI.Canon4
import CanonLaw.BookVII.Parallel.Agent2Supplement
import CanonLaw.Proofs.ContinuationInteractions
import CanonLaw.Proofs.LocalInteractions
import CanonLaw.Review.BacklogIVVII
import CanonLaw.Review.BooksIIIII
import CanonLaw.Review.BooksIIVI
import CanonLaw.Review.BooksIIVII
import CanonLaw.Review.BooksIVVII
import CanonLaw.Review.Foundations
import CanonLaw.Stage7.AdministratorOfficeIntegration
import CanonLaw.Stage7.AlienationPermissionIntegration
import CanonLaw.Stage7.ClergySupportIntegration
import CanonLaw.Stage7.CollectionCompetenceIntegration
import CanonLaw.Stage7.ConfirmationRegisterIntegration
import CanonLaw.Stage7.ConsentProcedureIntegration
import CanonLaw.Stage7.ContractEvidenceIntegration
import CanonLaw.Stage7.ExecutionPrescriptionIntegration
import CanonLaw.Stage7.FinanceOfficerIntegration
import CanonLaw.Stage7.FoundationPurposeIntegration
import CanonLaw.Stage7.InstituteChurchPermissionIntegration
import CanonLaw.Stage7.LiturgicalEditionIntegration
import CanonLaw.Stage7.MarriageRegisterIntegration
import CanonLaw.Stage7.OfferingRecordsIntegration
import CanonLaw.Stage7.OrdinaryClassificationIntegration
import CanonLaw.Stage7.OrdinaryCompetenceIntegration
import CanonLaw.Stage7.ParishGoodsIntegration
import CanonLaw.Stage7.PastoralAnointingIntegration
import CanonLaw.Stage7.PastoralConfirmationIntegration
import CanonLaw.Stage7.PenalIntegration
import CanonLaw.Stage7.PiousGoodsIntegration
import CanonLaw.Stage7.SacramentalProcedure
import CanonLaw.Stage7.SeminaryConfessionIntegration
import CanonLaw.Stage7.SpecifiedFacultyIntegration
import CanonLaw.Stage7.UrgentDispensationIntegration

theorem stage8_map_011c11357cdc690e
    (Church : Type)
    (latin : Church)
    (church : Church)
    (r : CanonLaw.BookI.Canon4.Reading)
    (f : CanonLaw.BookI.Canon4.Facts)
    (atom_643b44d0a3baef3b : Prop)
    (h_atom_643b44d0a3baef3b : atom_643b44d0a3baef3b ↔ (church ≠ latin))
    (atom_540f2cdbae8b4133 : Prop)
    (h_atom_540f2cdbae8b4133 : atom_540f2cdbae8b4133 ↔ (CanonLaw.BookI.Canon4.scopedProtection latin church r f))
    : ((atom_643b44d0a3baef3b) → (¬ (atom_540f2cdbae8b4133))) := by
  intro h_pre_0
  exact (fun stage8_h_1 => (@CanonLaw.BookI.Canon4.outside_scope Church latin church r f ((h_atom_643b44d0a3baef3b.mp h_pre_0))) (h_atom_540f2cdbae8b4133.mp stage8_h_1))

theorem stage8_map_e72c9cd20ad2cb85
    (p : CanonLaw.Stage4.PenalLaw.DecreePenaltyPrerequisitesByCanon1342)
    (canon1728Proceeding : CanonLaw.Ontology.EventId)
    (canon1342Proceeding : CanonLaw.Ontology.EventId)
    (atom_92ab7ecaf3a86abb : Prop)
    (h_atom_92ab7ecaf3a86abb : atom_92ab7ecaf3a86abb ↔ (canon1728Proceeding = canon1342Proceeding))
    (atom_508cb50fc06acc19 : Prop)
    (h_atom_508cb50fc06acc19 : atom_508cb50fc06acc19 ↔ (CanonLaw.BookVII.Parallel.Agent2Supplement.selectedPenalRouteCompliesWithCanon1342
  CanonLaw.Stage4.PenalLaw.PenalProcedureRoute.extrajudicial p))
    (atom_49d0e5735d839d9c : Prop)
    (h_atom_49d0e5735d839d9c : atom_49d0e5735d839d9c ↔ (CanonLaw.Stage4.PenalLaw.DecreePenaltyPrerequisitesByCanon1342.accusationAndEvidenceCommunicated p = true))
    (atom_7084dd2fe0dc2a0d : Prop)
    (h_atom_7084dd2fe0dc2a0d : atom_7084dd2fe0dc2a0d ↔ (CanonLaw.Stage4.PenalLaw.DecreePenaltyPrerequisitesByCanon1342.defenseOpportunityProvided p = true))
    (atom_5d444cb5128f0633 : Prop)
    (h_atom_5d444cb5128f0633 : atom_5d444cb5128f0633 ↔ (CanonLaw.Stage4.PenalLaw.DecreePenaltyPrerequisitesByCanon1342.decreeIssuerHasMoralCertainty p = true))
    : ((atom_92ab7ecaf3a86abb) → ((atom_508cb50fc06acc19) → ((atom_92ab7ecaf3a86abb) ∧ ((atom_49d0e5735d839d9c) ∧ ((atom_7084dd2fe0dc2a0d) ∧ (atom_5d444cb5128f0633)))))) := by
  intro h_pre_0 h_pre_1
  exact (And.intro ((h_atom_92ab7ecaf3a86abb.mpr (@CanonLaw.BookVII.Parallel.Agent2Supplement.canon1728p1_extrajudicial_route_inherits_canon1342_defense_and_certainty_safeguards p canon1728Proceeding canon1342Proceeding ((h_atom_92ab7ecaf3a86abb.mp h_pre_0)) ((h_atom_508cb50fc06acc19.mp h_pre_1))).1)) ((And.intro ((h_atom_49d0e5735d839d9c.mpr (@CanonLaw.BookVII.Parallel.Agent2Supplement.canon1728p1_extrajudicial_route_inherits_canon1342_defense_and_certainty_safeguards p canon1728Proceeding canon1342Proceeding ((h_atom_92ab7ecaf3a86abb.mp h_pre_0)) ((h_atom_508cb50fc06acc19.mp h_pre_1))).2.1)) ((And.intro ((h_atom_7084dd2fe0dc2a0d.mpr (@CanonLaw.BookVII.Parallel.Agent2Supplement.canon1728p1_extrajudicial_route_inherits_canon1342_defense_and_certainty_safeguards p canon1728Proceeding canon1342Proceeding ((h_atom_92ab7ecaf3a86abb.mp h_pre_0)) ((h_atom_508cb50fc06acc19.mp h_pre_1))).2.2.1)) ((h_atom_5d444cb5128f0633.mpr (@CanonLaw.BookVII.Parallel.Agent2Supplement.canon1728p1_extrajudicial_route_inherits_canon1342_defense_and_certainty_safeguards p canon1728Proceeding canon1342Proceeding ((h_atom_92ab7ecaf3a86abb.mp h_pre_0)) ((h_atom_508cb50fc06acc19.mp h_pre_1))).2.2.2)))))))

theorem stage8_map_2773d9475f652719
    (atom_04da86b63d0d1bc0 : Prop)
    (h_atom_04da86b63d0d1bc0 : atom_04da86b63d0d1bc0 ↔ (CanonLaw.BookV.Canon1277.extraordinaryAdministrationConsentGate true true = true))
    (atom_e99d413d59a62561 : Prop)
    (h_atom_e99d413d59a62561 : atom_e99d413d59a62561 ↔ (CanonLaw.BookV.Canon1281.extraordinaryActInvalidity true true = true))
    (atom_3a43b6d8e5ef7e27 : Prop)
    (h_atom_3a43b6d8e5ef7e27 : atom_3a43b6d8e5ef7e27 ↔ (CanonLaw.BookV.Canon1292.holySeeAlienationPermissionRequired true false false = true))
    : ((atom_04da86b63d0d1bc0) ∧ ((atom_e99d413d59a62561) ∧ (atom_3a43b6d8e5ef7e27))) := by
  exact (And.intro ((h_atom_04da86b63d0d1bc0.mpr (@CanonLaw.ContinuationInteractions.administration_consent_not_alienation_permission).1)) ((And.intro ((h_atom_e99d413d59a62561.mpr (@CanonLaw.ContinuationInteractions.administration_consent_not_alienation_permission).2.1)) ((h_atom_3a43b6d8e5ef7e27.mpr (@CanonLaw.ContinuationInteractions.administration_consent_not_alienation_permission).2.2)))))

theorem stage8_map_1a9a6eefc7981593
    (atom_739223799dd68767 : Prop)
    (h_atom_739223799dd68767 : atom_739223799dd68767 ↔ (CanonLaw.BookVII.Canon1734.priorPetitionTimeliness 10 = true))
    (atom_e9c75fa733b70857 : Prop)
    (h_atom_e9c75fa733b70857 : atom_e9c75fa733b70857 ↔ (CanonLaw.BookVII.Canon1734.priorPetitionTimeliness 12 = false))
    (atom_ec7bbf0600fde1eb : Prop)
    (h_atom_ec7bbf0600fde1eb : atom_ec7bbf0600fde1eb ↔ (CanonLaw.BookVII.Canon1737.recourseTimeliness 12 = true))
    (atom_fd82dad10ae757b7 : Prop)
    (h_atom_fd82dad10ae757b7 : atom_fd82dad10ae757b7 ↔ (CanonLaw.BookVII.Canon1737.recourseTimeliness 16 = false))
    : ((atom_739223799dd68767) ∧ ((atom_e9c75fa733b70857) ∧ ((atom_ec7bbf0600fde1eb) ∧ (atom_fd82dad10ae757b7)))) := by
  exact (And.intro ((h_atom_739223799dd68767.mpr (@CanonLaw.ContinuationInteractions.administrative_clock_distinction).1)) ((And.intro ((h_atom_e9c75fa733b70857.mpr (@CanonLaw.ContinuationInteractions.administrative_clock_distinction).2.1)) ((And.intro ((h_atom_ec7bbf0600fde1eb.mpr (@CanonLaw.ContinuationInteractions.administrative_clock_distinction).2.2.1)) ((h_atom_fd82dad10ae757b7.mpr (@CanonLaw.ContinuationInteractions.administrative_clock_distinction).2.2.2)))))))

theorem stage8_map_3895559df23877cb
    (atom_f3a85afe1f56ee70 : Prop)
    (h_atom_f3a85afe1f56ee70 : atom_f3a85afe1f56ee70 ↔ (CanonLaw.BookIV.Canon842.otherSacramentValidityGate true = true))
    (atom_f23a0400945a26cc : Prop)
    (h_atom_f23a0400945a26cc : atom_f23a0400945a26cc ↔ (CanonLaw.BookIV.Canon889.recipientCapacity true false = false))
    : ((atom_f3a85afe1f56ee70) ∧ (atom_f23a0400945a26cc)) := by
  exact (And.intro ((h_atom_f3a85afe1f56ee70.mpr (@CanonLaw.ContinuationInteractions.baptism_not_confirmation_capacity).1)) ((h_atom_f23a0400945a26cc.mpr (@CanonLaw.ContinuationInteractions.baptism_not_confirmation_capacity).2)))

theorem stage8_map_4980bd9445e24d80
    (atom_b0820f42639ac649 : Prop)
    (h_atom_b0820f42639ac649 : atom_b0820f42639ac649 ↔ (CanonLaw.BookVII.Canon1683.brieferProcessGate true false true true = true))
    (atom_d623f81c7eae54b3 : Prop)
    (h_atom_d623f81c7eae54b3 : atom_d623f81c7eae54b3 ↔ (CanonLaw.BookVII.Canon1687.bishopNullityDecisionGate true true true false = false))
    (atom_922607d95c0fffaf : Prop)
    (h_atom_922607d95c0fffaf : atom_922607d95c0fffaf ↔ (CanonLaw.BookVII.Canon1687.ordinaryReferralDuty true false = true))
    : ((atom_b0820f42639ac649) ∧ ((atom_d623f81c7eae54b3) ∧ (atom_922607d95c0fffaf))) := by
  exact (And.intro ((h_atom_b0820f42639ac649.mpr (@CanonLaw.ContinuationInteractions.briefer_track_not_affirmative_sentence).1)) ((And.intro ((h_atom_d623f81c7eae54b3.mpr (@CanonLaw.ContinuationInteractions.briefer_track_not_affirmative_sentence).2.1)) ((h_atom_922607d95c0fffaf.mpr (@CanonLaw.ContinuationInteractions.briefer_track_not_affirmative_sentence).2.2)))))

theorem stage8_map_656e8269abe17fe0
    (baptized : Bool)
    (notConfirmed : Bool)
    (atom_da6d40c19d2695f4 : Prop)
    (h_atom_da6d40c19d2695f4 : atom_da6d40c19d2695f4 ↔ (CanonLaw.BookIV.Canon889.recipientCapacity baptized notConfirmed = true))
    (atom_b296d5c60c6e0aec : Prop)
    (h_atom_b296d5c60c6e0aec : atom_b296d5c60c6e0aec ↔ (CanonLaw.BookIV.Canon842.otherSacramentValidityGate baptized = true))
    : ((atom_da6d40c19d2695f4) → (atom_b296d5c60c6e0aec)) := by
  intro h_pre_0
  exact (h_atom_b296d5c60c6e0aec.mpr (@CanonLaw.ContinuationInteractions.confirmation_implies_baptism baptized notConfirmed ((h_atom_da6d40c19d2695f4.mp h_pre_0))))

theorem stage8_map_efa1746e7308ecb4
    (ordinaryFaculty : Bool)
    (accomplice : Bool)
    (atom_ee2f73a7b196dc63 : Prop)
    (h_atom_ee2f73a7b196dc63 : atom_ee2f73a7b196dc63 ↔ (CanonLaw.BookIV.Canon966.absolutionMinisterValidityGate true
    (ordinaryFaculty || CanonLaw.BookIV.Canon976.deathAbsolutionFaculty true true) =
  true))
    (atom_24fbd117d3fc6a8f : Prop)
    (h_atom_24fbd117d3fc6a8f : atom_24fbd117d3fc6a8f ↔ (CanonLaw.BookIV.Canon977.accompliceInvalidity accomplice false = false))
    : ((atom_ee2f73a7b196dc63) ∧ (atom_24fbd117d3fc6a8f)) := by
  exact (And.intro ((h_atom_ee2f73a7b196dc63.mpr (@CanonLaw.ContinuationInteractions.death_danger_faculty ordinaryFaculty accomplice).1)) ((h_atom_24fbd117d3fc6a8f.mpr (@CanonLaw.ContinuationInteractions.death_danger_faculty ordinaryFaculty accomplice).2)))

theorem stage8_map_a20a2d4461aad1ca
    (publicGood : Bool)
    (graveDanger : Bool)
    (atom_8ccab627262e7527 : Prop)
    (h_atom_8ccab627262e7527 : atom_8ccab627262e7527 ↔ (CanonLaw.BookVII.Canon1598.restrictedActDisclosureGate publicGood graveDanger false = false))
    (atom_8a590da0eac4c85c : Prop)
    (h_atom_8a590da0eac4c85c : atom_8a590da0eac4c85c ↔ (CanonLaw.BookVII.Canon1620.defenseDenialIrremediableNullity true = true))
    : ((atom_8ccab627262e7527) ∧ (atom_8a590da0eac4c85c)) := by
  exact (And.intro ((h_atom_8ccab627262e7527.mpr (@CanonLaw.ContinuationInteractions.defense_denial_not_disclosure_exception publicGood graveDanger).1)) ((h_atom_8a590da0eac4c85c.mpr (@CanonLaw.ContinuationInteractions.defense_denial_not_disclosure_exception publicGood graveDanger).2)))

theorem stage8_map_6747db48f61de415
    (atom_0844587dee85b9be : Prop)
    (h_atom_0844587dee85b9be : atom_0844587dee85b9be ↔ (CanonLaw.BookIV.Canon1116.witnessOnlyException true true true false 2 = true))
    (atom_c34403d1ad608091 : Prop)
    (h_atom_c34403d1ad608091 : atom_c34403d1ad608091 ↔ (CanonLaw.BookIV.Canon1085.priorBondInvalidity true = true))
    (atom_f89dc68983909130 : Prop)
    (h_atom_f89dc68983909130 : atom_f89dc68983909130 ↔ (CanonLaw.BookIV.Canon1141.humanDissolutionBar true true true = true))
    : ((atom_0844587dee85b9be) ∧ ((atom_c34403d1ad608091) ∧ (atom_f89dc68983909130))) := by
  exact (And.intro ((h_atom_0844587dee85b9be.mpr (@CanonLaw.ContinuationInteractions.extraordinary_form_not_bond_dispensation).1)) ((And.intro ((h_atom_c34403d1ad608091.mpr (@CanonLaw.ContinuationInteractions.extraordinary_form_not_bond_dispensation).2.1)) ((h_atom_f89dc68983909130.mpr (@CanonLaw.ContinuationInteractions.extraordinary_form_not_bond_dispensation).2.2)))))

theorem stage8_map_ce8d911592317c78
    (atom_62dbe60772d00a92 : Prop)
    (h_atom_62dbe60772d00a92 : atom_62dbe60772d00a92 ↔ (CanonLaw.BookVII.Canon1679.firstNullitySentenceExecutiveGate true true true = true))
    (atom_1160d9c3660d993c : Prop)
    (h_atom_1160d9c3660d993c : atom_1160d9c3660d993c ↔ (CanonLaw.BookVII.Canon1682.priorBondProceduralBarLifted true false = true))
    (atom_2b52ccc8a23bfc39 : Prop)
    (h_atom_2b52ccc8a23bfc39 : atom_2b52ccc8a23bfc39 ↔ (CanonLaw.BookVII.Canon1643.statusCaseFinalityBar true = true))
    (atom_28c72920ffbee7d3 : Prop)
    (h_atom_28c72920ffbee7d3 : atom_28c72920ffbee7d3 ↔ (CanonLaw.BookVII.Canon1641.concordantSentenceFinalityGround true true true true false = false))
    (atom_93d69a73422e60db : Prop)
    (h_atom_93d69a73422e60db : atom_93d69a73422e60db ↔ (CanonLaw.BookVII.Canon1712.clericalStateLoss false = false))
    : ((atom_62dbe60772d00a92) ∧ ((atom_1160d9c3660d993c) ∧ ((atom_2b52ccc8a23bfc39) ∧ ((atom_28c72920ffbee7d3) ∧ (atom_93d69a73422e60db))))) := by
  exact (And.intro ((h_atom_62dbe60772d00a92.mpr (@CanonLaw.ContinuationInteractions.marriage_executory_not_res_judicata).1)) ((And.intro ((h_atom_1160d9c3660d993c.mpr (@CanonLaw.ContinuationInteractions.marriage_executory_not_res_judicata).2.1)) ((And.intro ((h_atom_2b52ccc8a23bfc39.mpr (@CanonLaw.ContinuationInteractions.marriage_executory_not_res_judicata).2.2.1)) ((And.intro ((h_atom_28c72920ffbee7d3.mpr (@CanonLaw.ContinuationInteractions.marriage_executory_not_res_judicata).2.2.2.1)) ((h_atom_93d69a73422e60db.mpr (@CanonLaw.ContinuationInteractions.marriage_executory_not_res_judicata).2.2.2.2)))))))))

theorem stage8_map_4f1617b475806aa3
    (atom_4e880a73982a2bb4 : Prop)
    (h_atom_4e880a73982a2bb4 : atom_4e880a73982a2bb4 ↔ (CanonLaw.BookVI.Canon1323.ageExemption 15 = true))
    (atom_fef88089ac675805 : Prop)
    (h_atom_fef88089ac675805 : atom_fef88089ac675805 ↔ (CanonLaw.BookVI.Canon1323.ageExemption 16 = false))
    (atom_44e8298bddf55cf7 : Prop)
    (h_atom_44e8298bddf55cf7 : atom_44e8298bddf55cf7 ↔ (CanonLaw.BookVI.Canon1324.minorMitigation 16 = true))
    (atom_499ce685ae922ba8 : Prop)
    (h_atom_499ce685ae922ba8 : atom_499ce685ae922ba8 ↔ (CanonLaw.BookVI.Canon1324.minorMitigation 17 = true))
    (atom_df103540fa0f3e80 : Prop)
    (h_atom_df103540fa0f3e80 : atom_df103540fa0f3e80 ↔ (CanonLaw.BookI.Canon97.major 18 = true))
    (atom_7447d6b2f5cdbd56 : Prop)
    (h_atom_7447d6b2f5cdbd56 : atom_7447d6b2f5cdbd56 ↔ (CanonLaw.ContinuationInteractions.automaticSanctionScreen 15 true true true true false false = false))
    (atom_ac3f01144e0db633 : Prop)
    (h_atom_ac3f01144e0db633 : atom_ac3f01144e0db633 ↔ (CanonLaw.ContinuationInteractions.automaticSanctionScreen 17 true true true true false false = false))
    (atom_87438f689b085601 : Prop)
    (h_atom_87438f689b085601 : atom_87438f689b085601 ↔ (CanonLaw.ContinuationInteractions.automaticSanctionScreen 18 true true true true false false = true))
    : ((atom_4e880a73982a2bb4) ∧ ((atom_fef88089ac675805) ∧ ((atom_44e8298bddf55cf7) ∧ ((atom_499ce685ae922ba8) ∧ ((atom_df103540fa0f3e80) ∧ ((atom_7447d6b2f5cdbd56) ∧ ((atom_ac3f01144e0db633) ∧ (atom_87438f689b085601)))))))) := by
  exact (And.intro ((h_atom_4e880a73982a2bb4.mpr (@CanonLaw.ContinuationInteractions.minor_penal_boundary).1)) ((And.intro ((h_atom_fef88089ac675805.mpr (@CanonLaw.ContinuationInteractions.minor_penal_boundary).2.1)) ((And.intro ((h_atom_44e8298bddf55cf7.mpr (@CanonLaw.ContinuationInteractions.minor_penal_boundary).2.2.1)) ((And.intro ((h_atom_499ce685ae922ba8.mpr (@CanonLaw.ContinuationInteractions.minor_penal_boundary).2.2.2.1)) ((And.intro ((h_atom_df103540fa0f3e80.mpr (@CanonLaw.ContinuationInteractions.minor_penal_boundary).2.2.2.2.1)) ((And.intro ((h_atom_7447d6b2f5cdbd56.mpr (@CanonLaw.ContinuationInteractions.minor_penal_boundary).2.2.2.2.2.1)) ((And.intro ((h_atom_ac3f01144e0db633.mpr (@CanonLaw.ContinuationInteractions.minor_penal_boundary).2.2.2.2.2.2.1)) ((h_atom_87438f689b085601.mpr (@CanonLaw.ContinuationInteractions.minor_penal_boundary).2.2.2.2.2.2.2)))))))))))))))

theorem stage8_map_60d53cdd87f80764
    (age : Nat)
    (offence : Bool)
    (externalViolation : Bool)
    (imputability : Bool)
    (culpability : Bool)
    (exemption : Bool)
    (atom_024c6f2e6ca8facc : Prop)
    (h_atom_024c6f2e6ca8facc : atom_024c6f2e6ca8facc ↔ (CanonLaw.ContinuationInteractions.automaticSanctionScreen age offence externalViolation imputability culpability
    exemption true =
  false))
    : (atom_024c6f2e6ca8facc) := by
  exact (h_atom_024c6f2e6ca8facc.mpr (@CanonLaw.ContinuationInteractions.other_mitigation_blocks_automatic age offence externalViolation imputability culpability exemption))

theorem stage8_map_c97335933885262a
    (equity : Bool)
    (souls : Bool)
    (atom_603061fc22cafd46 : Prop)
    (h_atom_603061fc22cafd46 : atom_603061fc22cafd46 ↔ (CanonLaw.BookVII.Canon1747.replacementPastorBar true = true))
    (atom_2f3d2f8c1e2b9f4b : Prop)
    (h_atom_2f3d2f8c1e2b9f4b : atom_2f3d2f8c1e2b9f4b ↔ (CanonLaw.BookVII.Canon1752.transferReviewGate true false equity souls = false))
    : ((atom_603061fc22cafd46) ∧ (atom_2f3d2f8c1e2b9f4b)) := by
  exact (And.intro ((h_atom_603061fc22cafd46.mpr (@CanonLaw.ContinuationInteractions.transfer_equity_does_not_waive_1747 equity souls).1)) ((h_atom_2f3d2f8c1e2b9f4b.mpr (@CanonLaw.ContinuationInteractions.transfer_equity_does_not_waive_1747 equity souls).2)))

theorem stage8_map_31cd59f841599a73
    (atom_7d023775315ca23b : Prop)
    (h_atom_7d023775315ca23b : atom_7d023775315ca23b ↔ (CanonLaw.BookII.Canon308.dismissalBar true false true = true))
    (atom_93c30e22a2d53120 : Prop)
    (h_atom_93c30e22a2d53120 : atom_93c30e22a2d53120 ↔ (CanonLaw.BookII.Canon306.associationBenefits true false = true))
    : ((atom_7d023775315ca23b) ∧ (atom_93c30e22a2d53120)) := by
  exact (And.intro ((h_atom_7d023775315ca23b.mpr (@CanonLaw.LocalInteractions.association_unlawful_dismissal_model).1)) ((h_atom_93c30e22a2d53120.mpr (@CanonLaw.LocalInteractions.association_unlawful_dismissal_model).2)))

theorem stage8_map_2fe19e250fc23465
    (atom_3e3eac30ae01ee6d : Prop)
    (h_atom_3e3eac30ae01ee6d : atom_3e3eac30ae01ee6d ↔ (CanonLaw.BookI.Canon115.aggregateSizeGate 1 = false))
    (atom_3c18fe2ba3603d7f : Prop)
    (h_atom_3c18fe2ba3603d7f : atom_3c18fe2ba3603d7f ↔ (CanonLaw.BookI.Canon120.lastMemberExercise 1 true true = true))
    (atom_fedbc146e262c820 : Prop)
    (h_atom_fedbc146e262c820 : atom_fedbc146e262c820 ↔ (CanonLaw.BookI.Canon120.extinctionGround false 0 false false false = false))
    : ((atom_3e3eac30ae01ee6d) ∧ ((atom_3c18fe2ba3603d7f) ∧ (atom_fedbc146e262c820))) := by
  exact (And.intro ((h_atom_3e3eac30ae01ee6d.mpr (@CanonLaw.LocalInteractions.formation_threshold_not_survival_threshold).1)) ((And.intro ((h_atom_3c18fe2ba3603d7f.mpr (@CanonLaw.LocalInteractions.formation_threshold_not_survival_threshold).2.1)) ((h_atom_fedbc146e262c820.mpr (@CanonLaw.LocalInteractions.formation_threshold_not_survival_threshold).2.2)))))

theorem stage8_map_6e646fdf5bcb7f6c
    (business : Bool)
    (permission : Bool)
    (civilPower : Bool)
    (atom_a4cde3adf36220f8 : Prop)
    (h_atom_a4cde3adf36220f8 : atom_a4cde3adf36220f8 ↔ (CanonLaw.BookII.Canon286.businessBar true business permission (CanonLaw.BookII.Canon288.listedRulesBind true false) =
  false))
    (atom_4e1f8c557c04d6be : Prop)
    (h_atom_4e1f8c557c04d6be : atom_4e1f8c557c04d6be ↔ (CanonLaw.BookII.Canon285.civilOfficeBar true civilPower (CanonLaw.BookII.Canon288.listedRulesBind true false) = false))
    : ((atom_a4cde3adf36220f8) ∧ (atom_4e1f8c557c04d6be)) := by
  exact (And.intro ((h_atom_a4cde3adf36220f8.mpr (@CanonLaw.LocalInteractions.permanent_deacon_exception business permission civilPower).1)) ((h_atom_4e1f8c557c04d6be.mpr (@CanonLaw.LocalInteractions.permanent_deacon_exception business permission civilPower).2)))

theorem stage8_map_440da23c64339402
    (atom_3c9ebbf9512b16cc : Prop)
    (h_atom_3c9ebbf9512b16cc : atom_3c9ebbf9512b16cc ↔ (CanonLaw.BookI.Canon124.validityPresumption true = true))
    (atom_fcf2b669642ecb24 : Prop)
    (h_atom_fcf2b669642ecb24 : atom_fcf2b669642ecb24 ↔ (CanonLaw.BookI.Canon126.invalidityGround true true = true))
    : ((atom_3c9ebbf9512b16cc) ∧ (atom_fcf2b669642ecb24)) := by
  exact (And.intro ((h_atom_3c9ebbf9512b16cc.mpr (@CanonLaw.LocalInteractions.presumption_and_rebuttal_can_coexist).1)) ((h_atom_fcf2b669642ecb24.mpr (@CanonLaw.LocalInteractions.presumption_and_rebuttal_can_coexist).2)))

theorem stage8_map_2c57d6b6a89fe3cd
    (r : CanonLaw.BookI.Canon4.Reading)
    (f : CanonLaw.BookI.Canon4.Facts)
    (atom_429aff04976a2fb4 : Prop)
    (h_atom_429aff04976a2fb4 : atom_429aff04976a2fb4 ↔ (CanonLaw.BookI.Canon4.isProtected r f))
    (atom_160d3f20b3846b7e : Prop)
    (h_atom_160d3f20b3846b7e : atom_160d3f20b3846b7e ↔ (CanonLaw.BookI.Canon6.abrogates1917 true true = true))
    (atom_1b51c5140a0cc333 : Prop)
    (h_atom_1b51c5140a0cc333 : atom_1b51c5140a0cc333 ↔ (CanonLaw.BookI.Canon4.Complies r f (some (CanonLaw.BookI.Canon4.Facts.title f))))
    : ((atom_429aff04976a2fb4) → ((atom_160d3f20b3846b7e) ∧ (atom_1b51c5140a0cc333))) := by
  intro h_pre_0
  exact (And.intro ((h_atom_160d3f20b3846b7e.mpr (@CanonLaw.LocalInteractions.repeal_compatible_with_title r f ((h_atom_429aff04976a2fb4.mp h_pre_0))).1)) ((h_atom_1b51c5140a0cc333.mpr (@CanonLaw.LocalInteractions.repeal_compatible_with_title r f ((h_atom_429aff04976a2fb4.mp h_pre_0))).2)))

theorem stage8_map_ca5380790daf24b3
    (atom_98bf54de5619af14 : Prop)
    (h_atom_98bf54de5619af14 : atom_98bf54de5619af14 ↔ (CanonLaw.BookIV.Canon849.baptismSalvificNecessityDescription false true = true))
    (atom_b3a65bb67eb198f8 : Prop)
    (h_atom_b3a65bb67eb198f8 : atom_b3a65bb67eb198f8 ↔ (CanonLaw.BookIV.Canon842.otherSacramentValidityGate false = false))
    : ((atom_98bf54de5619af14) ∧ (atom_b3a65bb67eb198f8)) := by
  exact (And.intro ((h_atom_98bf54de5619af14.mpr (@CanonLaw.Review.BacklogIVVII.desireDoesNotEstablishActualBaptism).1)) ((h_atom_b3a65bb67eb198f8.mpr (@CanonLaw.Review.BacklogIVVII.desireDoesNotEstablishActualBaptism).2)))

theorem stage8_map_a0bb8bc031f55b3b
    (atom_84ae31b96a45f2a9 : Prop)
    (h_atom_84ae31b96a45f2a9 : atom_84ae31b96a45f2a9 ↔ (CanonLaw.BookIII.Canon808.catholicUniversityNameGate true = true))
    (atom_76d8851ffba46c62 : Prop)
    (h_atom_76d8851ffba46c62 : atom_76d8851ffba46c62 ↔ (CanonLaw.BookIII.Canon817.canonicalDegreeGate false false = false))
    : ((atom_84ae31b96a45f2a9) ∧ (atom_76d8851ffba46c62)) := by
  exact (And.intro ((h_atom_84ae31b96a45f2a9.mpr (@CanonLaw.Review.BooksIIIII.catholic_name_consent_not_canonical_degree_authority).1)) ((h_atom_76d8851ffba46c62.mpr (@CanonLaw.Review.BooksIIIII.catholic_name_consent_not_canonical_degree_authority).2)))

theorem stage8_map_663a7a81b1aa8df9
    (atom_56458c06b57e8c53 : Prop)
    (h_atom_56458c06b57e8c53 : atom_56458c06b57e8c53 ↔ (CanonLaw.BookVI.Canon1347.contemptPurgedGate true false true = true))
    (atom_7f8a64dc1b8990db : Prop)
    (h_atom_7f8a64dc1b8990db : atom_7f8a64dc1b8990db ↔ (CanonLaw.BookVI.Canon1358.censureRemissionGate true false = false))
    : ((atom_56458c06b57e8c53) ∧ (atom_7f8a64dc1b8990db)) := by
  exact (And.intro ((h_atom_56458c06b57e8c53.mpr (@CanonLaw.Review.BooksIIVI.repentance_promise_not_always_sufficient_for_remission).1)) ((h_atom_7f8a64dc1b8990db.mpr (@CanonLaw.Review.BooksIIVI.repentance_promise_not_always_sufficient_for_remission).2)))

theorem stage8_map_41e15619a04f4c58
    (atom_fef88089ac675805 : Prop)
    (h_atom_fef88089ac675805 : atom_fef88089ac675805 ↔ (CanonLaw.BookVI.Canon1323.ageExemption 16 = false))
    (atom_44e8298bddf55cf7 : Prop)
    (h_atom_44e8298bddf55cf7 : atom_44e8298bddf55cf7 ↔ (CanonLaw.BookVI.Canon1324.minorMitigation 16 = true))
    : ((atom_fef88089ac675805) ∧ (atom_44e8298bddf55cf7)) := by
  exact (And.intro ((h_atom_fef88089ac675805.mpr (@CanonLaw.Review.BooksIIVI.sixteen_mitigated_not_age_exempt).1)) ((h_atom_44e8298bddf55cf7.mpr (@CanonLaw.Review.BooksIIVI.sixteen_mitigated_not_age_exempt).2)))

theorem stage8_map_fc4917f058933426
    (atom_e843c157e0754418 : Prop)
    (h_atom_e843c157e0754418 : atom_e843c157e0754418 ↔ (CanonLaw.BookVI.Canon1323.reasonLossExemption true true false = false))
    (atom_8bb65f3703965678 : Prop)
    (h_atom_8bb65f3703965678 : atom_8bb65f3703965678 ↔ (CanonLaw.BookVI.Canon1324.culpableDisturbanceMitigation true true false = true))
    : ((atom_e843c157e0754418) ∧ (atom_8bb65f3703965678)) := by
  exact (And.intro ((h_atom_e843c157e0754418.mpr (@CanonLaw.Review.BooksIIVII.culpable_disturbance_not_exemption).1)) ((h_atom_8bb65f3703965678.mpr (@CanonLaw.Review.BooksIIVII.culpable_disturbance_not_exemption).2)))

theorem stage8_map_90809b8599775ee7
    (defense : Bool)
    (aggressor : Bool)
    (moderation : Bool)
    (atom_1f5cbba0623efe47 : Prop)
    (h_atom_1f5cbba0623efe47 : atom_1f5cbba0623efe47 ↔ ((CanonLaw.BookVI.Canon1323.moderateDefenseExemption defense aggressor moderation &&
    CanonLaw.BookVI.Canon1324.excessiveDefenseMitigation defense aggressor moderation) =
  false))
    : (atom_1f5cbba0623efe47) := by
  exact (h_atom_1f5cbba0623efe47.mpr (@CanonLaw.Review.BooksIIVII.defensive_grounds_disjoint defense aggressor moderation))

theorem stage8_map_d1722f8760a5dad0
    (defense : Bool)
    (aggressor : Bool)
    (moderation : Bool)
    (atom_be86f529726a607c : Prop)
    (h_atom_be86f529726a607c : atom_be86f529726a607c ↔ ((CanonLaw.BookVI.Canon1323.moderateDefenseExemption defense aggressor moderation ||
    CanonLaw.BookVI.Canon1324.excessiveDefenseMitigation defense aggressor moderation) =
  (defense && aggressor)))
    : (atom_be86f529726a607c) := by
  exact (h_atom_be86f529726a607c.mpr (@CanonLaw.Review.BooksIIVII.defensive_grounds_partition defense aggressor moderation))

theorem stage8_map_3a79aaac5e7d0a99
    (atom_20d592c86ed3334c : Prop)
    (h_atom_20d592c86ed3334c : atom_20d592c86ed3334c ↔ (CanonLaw.BookVI.Canon1324.culpableDisturbanceMitigation true true true = false))
    (atom_1f26cd335366dc9b : Prop)
    (h_atom_1f26cd335366dc9b : atom_1f26cd335366dc9b ↔ (CanonLaw.BookVI.Canon1326.deliberateDisturbanceAggravation true false = true))
    : ((atom_20d592c86ed3334c) ∧ (atom_1f26cd335366dc9b)) := by
  exact (And.intro ((h_atom_20d592c86ed3334c.mpr (@CanonLaw.Review.BooksIIVII.deliberate_disturbance_not_mitigation).1)) ((h_atom_1f26cd335366dc9b.mpr (@CanonLaw.Review.BooksIIVII.deliberate_disturbance_not_mitigation).2)))

theorem stage8_map_f3e8890bb135a125
    (f : CanonLaw.Review.BooksIIVII.AutomaticPenaltyCase)
    (atom_d891cbb2c5a7b745 : Prop)
    (h_atom_d891cbb2c5a7b745 : atom_d891cbb2c5a7b745 ↔ (CanonLaw.Review.BooksIIVII.AutomaticPenaltyCase.otherExemptionEstablished f = true))
    (atom_c272840b6f1401f7 : Prop)
    (h_atom_c272840b6f1401f7 : atom_c272840b6f1401f7 ↔ (CanonLaw.Review.BooksIIVII.automaticPenaltyScreen f = false))
    : ((atom_d891cbb2c5a7b745) → (atom_c272840b6f1401f7)) := by
  intro h_pre_0
  exact (h_atom_c272840b6f1401f7.mpr (@CanonLaw.Review.BooksIIVII.explicit_exemption_blocks_automatic f ((h_atom_d891cbb2c5a7b745.mp h_pre_0))))

theorem stage8_map_280cff67c6f8a6d6
    (fear : Bool)
    (evil : Bool)
    (harm : Bool)
    (atom_2b01ab437a7923d6 : Prop)
    (h_atom_2b01ab437a7923d6 : atom_2b01ab437a7923d6 ↔ ((CanonLaw.BookVI.Canon1323.fearNecessityExemption fear (!evil) !harm &&
    CanonLaw.BookVI.Canon1324.fearNecessityMitigation fear evil harm) =
  false))
    : (atom_2b01ab437a7923d6) := by
  exact (h_atom_2b01ab437a7923d6.mpr (@CanonLaw.Review.BooksIIVII.fear_grounds_disjoint fear evil harm))

theorem stage8_map_44a41f51f8b995a2
    (fear : Bool)
    (evil : Bool)
    (harm : Bool)
    (atom_119ba479b7c898de : Prop)
    (h_atom_119ba479b7c898de : atom_119ba479b7c898de ↔ ((CanonLaw.BookVI.Canon1323.fearNecessityExemption fear (!evil) !harm ||
    CanonLaw.BookVI.Canon1324.fearNecessityMitigation fear evil harm) =
  fear))
    : (atom_119ba479b7c898de) := by
  exact (h_atom_119ba479b7c898de.mpr (@CanonLaw.Review.BooksIIVII.fear_grounds_exhaust_local_classification fear evil harm))

theorem stage8_map_ae8c8862853a4ef7
    (atom_f9c540e57e130f2e : Prop)
    (h_atom_f9c540e57e130f2e : atom_f9c540e57e130f2e ↔ (CanonLaw.BookVI.Canon1323.faultlessIgnoranceExemption false true false = false))
    (atom_87e25beef0cf2859 : Prop)
    (h_atom_87e25beef0cf2859 : atom_87e25beef0cf2859 ↔ (CanonLaw.BookVI.Canon1324.penaltyIgnoranceMitigation true true false = true))
    : ((atom_f9c540e57e130f2e) ∧ (atom_87e25beef0cf2859)) := by
  exact (And.intro ((h_atom_f9c540e57e130f2e.mpr (@CanonLaw.Review.BooksIIVII.ignorance_of_penalty_not_ignorance_of_violation).1)) ((h_atom_87e25beef0cf2859.mpr (@CanonLaw.Review.BooksIIVII.ignorance_of_penalty_not_ignorance_of_violation).2)))

theorem stage8_map_061ef53f65fa7def
    (f : CanonLaw.Review.BooksIIVII.AutomaticPenaltyCase)
    (atom_b91e358f0af8d62f : Prop)
    (h_atom_b91e358f0af8d62f : atom_b91e358f0af8d62f ↔ (CanonLaw.Review.BooksIIVII.AutomaticPenaltyCase.otherMandatoryMitigationEstablished f = true))
    (atom_c272840b6f1401f7 : Prop)
    (h_atom_c272840b6f1401f7 : atom_c272840b6f1401f7 ↔ (CanonLaw.Review.BooksIIVII.automaticPenaltyScreen f = false))
    : ((atom_b91e358f0af8d62f) → (atom_c272840b6f1401f7)) := by
  intro h_pre_0
  exact (h_atom_c272840b6f1401f7.mpr (@CanonLaw.Review.BooksIIVII.mandatory_mitigation_blocks_automatic f ((h_atom_b91e358f0af8d62f.mp h_pre_0))))

theorem stage8_map_d23bbc41c5764203
    (f : CanonLaw.Review.BooksIIVII.AutomaticPenaltyCase)
    (atom_f971da2c69373b7a : Prop)
    (h_atom_f971da2c69373b7a : atom_f971da2c69373b7a ↔ (CanonLaw.Review.BooksIIVII.AutomaticPenaltyCase.negligenceOnlyWithoutProvision f = true))
    (atom_c272840b6f1401f7 : Prop)
    (h_atom_c272840b6f1401f7 : atom_c272840b6f1401f7 ↔ (CanonLaw.Review.BooksIIVII.automaticPenaltyScreen f = false))
    : ((atom_f971da2c69373b7a) → (atom_c272840b6f1401f7)) := by
  intro h_pre_0
  exact (h_atom_c272840b6f1401f7.mpr (@CanonLaw.Review.BooksIIVII.negligence_without_provision_blocks_automatic f ((h_atom_f971da2c69373b7a.mp h_pre_0))))

theorem stage8_map_3b845b87c800f3c4
    (atom_b0820f42639ac649 : Prop)
    (h_atom_b0820f42639ac649 : atom_b0820f42639ac649 ↔ (CanonLaw.BookVII.Canon1683.brieferProcessGate true false true true = true))
    (atom_228bce8cb9ec03f8 : Prop)
    (h_atom_228bce8cb9ec03f8 : atom_228bce8cb9ec03f8 ↔ (CanonLaw.BookVII.Canon1687.brieferSentenceGate true true true true true false = false))
    (atom_922607d95c0fffaf : Prop)
    (h_atom_922607d95c0fffaf : atom_922607d95c0fffaf ↔ (CanonLaw.BookVII.Canon1687.ordinaryReferralDuty true false = true))
    : ((atom_b0820f42639ac649) ∧ ((atom_228bce8cb9ec03f8) ∧ (atom_922607d95c0fffaf))) := by
  exact (And.intro ((h_atom_b0820f42639ac649.mpr (@CanonLaw.Review.BooksIVVII.brieferEligibilityNotAffirmativeJudgment).1)) ((And.intro ((h_atom_228bce8cb9ec03f8.mpr (@CanonLaw.Review.BooksIVVII.brieferEligibilityNotAffirmativeJudgment).2.1)) ((h_atom_922607d95c0fffaf.mpr (@CanonLaw.Review.BooksIVVII.brieferEligibilityNotAffirmativeJudgment).2.2)))))

theorem stage8_map_702f738c9de0c42f
    (f : CanonLaw.Review.Foundations.CustomFormationFacts)
    (atom_ba99442f7134da90 : Prop)
    (h_atom_ba99442f7134da90 : atom_ba99442f7134da90 ↔ (CanonLaw.Review.Foundations.customFormationGate
    (CanonLaw.Review.Foundations.CustomFormationFacts.mk
      (CanonLaw.Review.Foundations.CustomFormationFacts.faithfulCommunity f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.capable f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.observedWithIntent f) true true
      (CanonLaw.Review.Foundations.CustomFormationFacts.contraryOrBeyond f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.reasonable f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.rejected f) true
      (CanonLaw.Review.Foundations.CustomFormationFacts.legitimate f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.continuous f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.years f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.futureProhibition f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.centenary f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.immemorial f)) =
  false))
    : (atom_ba99442f7134da90) := by
  exact (h_atom_ba99442f7134da90.mpr (@CanonLaw.Review.Foundations.divine_conflict_not_cured_by_approval f))

theorem stage8_map_1d8b3c5444e05391
    (f : CanonLaw.Review.Foundations.CustomFormationFacts)
    (atom_8ec7f25afad15fd6 : Prop)
    (h_atom_8ec7f25afad15fd6 : atom_8ec7f25afad15fd6 ↔ (CanonLaw.Review.Foundations.customFormationGate
    (CanonLaw.Review.Foundations.CustomFormationFacts.mk
      (CanonLaw.Review.Foundations.CustomFormationFacts.faithfulCommunity f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.capable f) false
      (CanonLaw.Review.Foundations.CustomFormationFacts.approvalAccordingToLaw f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.contraryDivine f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.contraryOrBeyond f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.reasonable f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.rejected f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.specialApproval f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.legitimate f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.continuous f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.years f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.futureProhibition f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.centenary f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.immemorial f)) =
  false))
    : (atom_8ec7f25afad15fd6) := by
  exact (h_atom_8ec7f25afad15fd6.mpr (@CanonLaw.Review.Foundations.formation_requires_legal_intent f))

theorem stage8_map_740cde739c206434
    (f : CanonLaw.Review.Foundations.CustomFormationFacts)
    (atom_5d86bd5df4ad336e : Prop)
    (h_atom_5d86bd5df4ad336e : atom_5d86bd5df4ad336e ↔ (CanonLaw.Review.Foundations.customFormationGate
    (CanonLaw.Review.Foundations.CustomFormationFacts.mk
      (CanonLaw.Review.Foundations.CustomFormationFacts.faithfulCommunity f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.capable f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.observedWithIntent f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.approvalAccordingToLaw f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.contraryDivine f) true
      (CanonLaw.Review.Foundations.CustomFormationFacts.reasonable f) true
      (CanonLaw.Review.Foundations.CustomFormationFacts.specialApproval f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.legitimate f)
      (CanonLaw.Review.Foundations.CustomFormationFacts.continuous f) 1000
      (CanonLaw.Review.Foundations.CustomFormationFacts.futureProhibition f) true
      (CanonLaw.Review.Foundations.CustomFormationFacts.immemorial f)) =
  false))
    : (atom_5d86bd5df4ad336e) := by
  exact (h_atom_5d86bd5df4ad336e.mpr (@CanonLaw.Review.Foundations.reprobated_contrary_custom_not_cured_by_duration f))

theorem stage8_map_21ca763c95be766c
    (atom_738aac1c294892f6 : Prop)
    (h_atom_738aac1c294892f6 : atom_738aac1c294892f6 ↔ (CanonLaw.Stage7.AdministratorOfficeIntegration.PowerGateByCanon427
    (CanonLaw.Stage7.AdministratorOfficeIntegration.AdministratorAssumptionCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "administrator-1") (CanonLaw.Ontology.EventId.mk "acceptance-1") none
      (CanonLaw.Ontology.Instant.mk 10) none true true true) =
  true))
    (atom_ae594781dbab9b2d : Prop)
    (h_atom_ae594781dbab9b2d : atom_ae594781dbab9b2d ↔ (CanonLaw.Stage7.AdministratorOfficeIntegration.ProfessionDutyByCanon833
    (CanonLaw.Stage7.AdministratorOfficeIntegration.AdministratorAssumptionCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "administrator-1") (CanonLaw.Ontology.EventId.mk "acceptance-1") none
      (CanonLaw.Ontology.Instant.mk 10) none true true true) =
  true))
    (atom_105d156517d15bc7 : Prop)
    (h_atom_105d156517d15bc7 : atom_105d156517d15bc7 ↔ (CanonLaw.Stage7.AdministratorOfficeIntegration.ProfessionDutySatisfiedBeforeAssumption
    (CanonLaw.Stage7.AdministratorOfficeIntegration.AdministratorAssumptionCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "administrator-1") (CanonLaw.Ontology.EventId.mk "acceptance-1") none
      (CanonLaw.Ontology.Instant.mk 10) none true true true) =
  false))
    : ((atom_738aac1c294892f6) ∧ ((atom_ae594781dbab9b2d) ∧ (atom_105d156517d15bc7))) := by
  exact (And.intro ((h_atom_738aac1c294892f6.mpr (@CanonLaw.Stage7.AdministratorOfficeIntegration.missed_profession_does_not_alter_the_local_power_gate).1)) ((And.intro ((h_atom_ae594781dbab9b2d.mpr (@CanonLaw.Stage7.AdministratorOfficeIntegration.missed_profession_does_not_alter_the_local_power_gate).2.1)) ((h_atom_105d156517d15bc7.mpr (@CanonLaw.Stage7.AdministratorOfficeIntegration.missed_profession_does_not_alter_the_local_power_gate).2.2)))))

theorem stage8_map_f8a8212ec2315107
    (c : CanonLaw.Stage7.AdministratorOfficeIntegration.AdministratorAssumptionCase)
    (atom_b4125bff84911b86 : Prop)
    (h_atom_b4125bff84911b86 : atom_b4125bff84911b86 ↔ (CanonLaw.Stage7.AdministratorOfficeIntegration.ProfessionDutyByCanon833 c = true))
    (atom_14de19680c5d0e9e : Prop)
    (h_atom_14de19680c5d0e9e : atom_14de19680c5d0e9e ↔ (CanonLaw.Stage7.AdministratorOfficeIntegration.AdministratorAssumptionCase.legitimateElection c = false))
    (atom_ce649193a947c4f2 : Prop)
    (h_atom_ce649193a947c4f2 : atom_ce649193a947c4f2 ↔ (CanonLaw.Stage7.AdministratorOfficeIntegration.PowerGateByCanon427 c = false))
    : ((atom_b4125bff84911b86) → ((atom_14de19680c5d0e9e) → ((atom_b4125bff84911b86) ∧ (atom_ce649193a947c4f2)))) := by
  intro h_pre_0 h_pre_1
  exact (And.intro ((h_atom_b4125bff84911b86.mpr (@CanonLaw.Stage7.AdministratorOfficeIntegration.profession_duty_alone_does_not_establish_power c ((h_atom_b4125bff84911b86.mp h_pre_0)) ((h_atom_14de19680c5d0e9e.mp h_pre_1))).1)) ((h_atom_ce649193a947c4f2.mpr (@CanonLaw.Stage7.AdministratorOfficeIntegration.profession_duty_alone_does_not_establish_power c ((h_atom_b4125bff84911b86.mp h_pre_0)) ((h_atom_14de19680c5d0e9e.mp h_pre_1))).2)))

theorem stage8_map_7a2460579d64b259
    (atom_4d4b13b93b80fc4a : Prop)
    (h_atom_4d4b13b93b80fc4a : atom_4d4b13b93b80fc4a ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.DiocesanAlienationConsentByCanon1292
    (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "religious-institute-2") (CanonLaw.Ontology.EventId.mk "alienation-event-1")
      true true true true true true true true true true true true) =
  true))
    (atom_db5ae6b5266c4bd7 : Prop)
    (h_atom_db5ae6b5266c4bd7 : atom_db5ae6b5266c4bd7 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.InstituteAlienationGateByCanon638
    (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "religious-institute-2") (CanonLaw.Ontology.EventId.mk "alienation-event-1")
      true true true true true true true true true true true true) =
  true))
    : ((atom_4d4b13b93b80fc4a) ∧ (atom_db5ae6b5266c4bd7)) := by
  exact (And.intro ((h_atom_4d4b13b93b80fc4a.mpr (@CanonLaw.Stage7.AlienationPermissionIntegration.alienation_positive_case).1)) ((h_atom_db5ae6b5266c4bd7.mpr (@CanonLaw.Stage7.AlienationPermissionIntegration.alienation_positive_case).2)))

theorem stage8_map_170b1c8bfa108d5f
    (c : CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase)
    (atom_08b429a98b340c21 : Prop)
    (h_atom_08b429a98b340c21 : atom_08b429a98b340c21 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.withinRegionalValueBand c = true))
    (atom_7fdf7a4468fbefbb : Prop)
    (h_atom_7fdf7a4468fbefbb : atom_7fdf7a4468fbefbb ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.subjectToDiocesanBishop c = true))
    (atom_69c229002003461f : Prop)
    (h_atom_69c229002003461f : atom_69c229002003461f ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.noCanon638Exception c = true))
    (atom_6c2e5d03d506bfd4 : Prop)
    (h_atom_6c2e5d03d506bfd4 : atom_6c2e5d03d506bfd4 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.financeCouncilConsent c = true))
    (atom_74ad9f84ed085271 : Prop)
    (h_atom_74ad9f84ed085271 : atom_74ad9f84ed085271 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.consultorsConsent c = true))
    (atom_d1d9358b5cc57fcc : Prop)
    (h_atom_d1d9358b5cc57fcc : atom_d1d9358b5cc57fcc ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.interestedPartiesConsent c = true))
    (atom_ba26edfb70d329af : Prop)
    (h_atom_ba26edfb70d329af : atom_ba26edfb70d329af ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.coveredTransaction c = true))
    (atom_9212229f35569b91 : Prop)
    (h_atom_9212229f35569b91 : atom_9212229f35569b91 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.superiorWrittenPermission c = true))
    (atom_dbe84c8675a131c7 : Prop)
    (h_atom_dbe84c8675a131c7 : atom_dbe84c8675a131c7 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.specialGoodsOrAboveLimit c = true))
    (atom_2bf65ece58b4c00a : Prop)
    (h_atom_2bf65ece58b4c00a : atom_2bf65ece58b4c00a ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.holySeePermission c = true))
    (atom_087fd9469cd570f7 : Prop)
    (h_atom_087fd9469cd570f7 : atom_087fd9469cd570f7 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.diocesanRightOrCanon615 c = true))
    (atom_040d89ec9603123b : Prop)
    (h_atom_040d89ec9603123b : atom_040d89ec9603123b ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.localOrdinaryWrittenConsent c = true))
    (atom_35168361da1cbcfb : Prop)
    (h_atom_35168361da1cbcfb : atom_35168361da1cbcfb ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.DiocesanAlienationConsentByCanon1292 c = true))
    (atom_8af903db987c9050 : Prop)
    (h_atom_8af903db987c9050 : atom_8af903db987c9050 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.InstituteAlienationGateByCanon638 c = true))
    : ((atom_08b429a98b340c21) → ((atom_7fdf7a4468fbefbb) → ((atom_69c229002003461f) → ((atom_6c2e5d03d506bfd4) → ((atom_74ad9f84ed085271) → ((atom_d1d9358b5cc57fcc) → ((atom_ba26edfb70d329af) → ((atom_9212229f35569b91) → ((atom_dbe84c8675a131c7) → ((atom_2bf65ece58b4c00a) → ((atom_087fd9469cd570f7) → ((atom_040d89ec9603123b) → ((atom_35168361da1cbcfb) ∧ (atom_8af903db987c9050)))))))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5 h_pre_6 h_pre_7 h_pre_8 h_pre_9 h_pre_10 h_pre_11
  exact (And.intro ((h_atom_35168361da1cbcfb.mpr (@CanonLaw.Stage7.AlienationPermissionIntegration.diocesan_and_institute_alienation_gates_compose c ((h_atom_08b429a98b340c21.mp h_pre_0)) ((h_atom_7fdf7a4468fbefbb.mp h_pre_1)) ((h_atom_69c229002003461f.mp h_pre_2)) ((h_atom_6c2e5d03d506bfd4.mp h_pre_3)) ((h_atom_74ad9f84ed085271.mp h_pre_4)) ((h_atom_d1d9358b5cc57fcc.mp h_pre_5)) ((h_atom_ba26edfb70d329af.mp h_pre_6)) ((h_atom_9212229f35569b91.mp h_pre_7)) ((h_atom_dbe84c8675a131c7.mp h_pre_8)) ((h_atom_2bf65ece58b4c00a.mp h_pre_9)) ((h_atom_087fd9469cd570f7.mp h_pre_10)) ((h_atom_040d89ec9603123b.mp h_pre_11))).1)) ((h_atom_8af903db987c9050.mpr (@CanonLaw.Stage7.AlienationPermissionIntegration.diocesan_and_institute_alienation_gates_compose c ((h_atom_08b429a98b340c21.mp h_pre_0)) ((h_atom_7fdf7a4468fbefbb.mp h_pre_1)) ((h_atom_69c229002003461f.mp h_pre_2)) ((h_atom_6c2e5d03d506bfd4.mp h_pre_3)) ((h_atom_74ad9f84ed085271.mp h_pre_4)) ((h_atom_d1d9358b5cc57fcc.mp h_pre_5)) ((h_atom_ba26edfb70d329af.mp h_pre_6)) ((h_atom_9212229f35569b91.mp h_pre_7)) ((h_atom_dbe84c8675a131c7.mp h_pre_8)) ((h_atom_2bf65ece58b4c00a.mp h_pre_9)) ((h_atom_087fd9469cd570f7.mp h_pre_10)) ((h_atom_040d89ec9603123b.mp h_pre_11))).2)))

theorem stage8_map_c8bc6905ce65441e
    (c : CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase)
    (atom_08b429a98b340c21 : Prop)
    (h_atom_08b429a98b340c21 : atom_08b429a98b340c21 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.withinRegionalValueBand c = true))
    (atom_7fdf7a4468fbefbb : Prop)
    (h_atom_7fdf7a4468fbefbb : atom_7fdf7a4468fbefbb ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.subjectToDiocesanBishop c = true))
    (atom_69c229002003461f : Prop)
    (h_atom_69c229002003461f : atom_69c229002003461f ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.noCanon638Exception c = true))
    (atom_6c2e5d03d506bfd4 : Prop)
    (h_atom_6c2e5d03d506bfd4 : atom_6c2e5d03d506bfd4 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.financeCouncilConsent c = true))
    (atom_74ad9f84ed085271 : Prop)
    (h_atom_74ad9f84ed085271 : atom_74ad9f84ed085271 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.consultorsConsent c = true))
    (atom_d1d9358b5cc57fcc : Prop)
    (h_atom_d1d9358b5cc57fcc : atom_d1d9358b5cc57fcc ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.interestedPartiesConsent c = true))
    (atom_ba26edfb70d329af : Prop)
    (h_atom_ba26edfb70d329af : atom_ba26edfb70d329af ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.coveredTransaction c = true))
    (atom_9212229f35569b91 : Prop)
    (h_atom_9212229f35569b91 : atom_9212229f35569b91 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.superiorWrittenPermission c = true))
    (atom_dbe84c8675a131c7 : Prop)
    (h_atom_dbe84c8675a131c7 : atom_dbe84c8675a131c7 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.specialGoodsOrAboveLimit c = true))
    (atom_b317693c523b183a : Prop)
    (h_atom_b317693c523b183a : atom_b317693c523b183a ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.holySeePermission c = false))
    (atom_46257640c6208325 : Prop)
    (h_atom_46257640c6208325 : atom_46257640c6208325 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase.diocesanRightOrCanon615 c = false))
    (atom_35168361da1cbcfb : Prop)
    (h_atom_35168361da1cbcfb : atom_35168361da1cbcfb ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.DiocesanAlienationConsentByCanon1292 c = true))
    (atom_4ed6d79f8cf0c447 : Prop)
    (h_atom_4ed6d79f8cf0c447 : atom_4ed6d79f8cf0c447 ↔ (CanonLaw.Stage7.AlienationPermissionIntegration.InstituteAlienationGateByCanon638 c = false))
    : ((atom_08b429a98b340c21) → ((atom_7fdf7a4468fbefbb) → ((atom_69c229002003461f) → ((atom_6c2e5d03d506bfd4) → ((atom_74ad9f84ed085271) → ((atom_d1d9358b5cc57fcc) → ((atom_ba26edfb70d329af) → ((atom_9212229f35569b91) → ((atom_dbe84c8675a131c7) → ((atom_b317693c523b183a) → ((atom_46257640c6208325) → ((atom_35168361da1cbcfb) ∧ (atom_4ed6d79f8cf0c447))))))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5 h_pre_6 h_pre_7 h_pre_8 h_pre_9 h_pre_10
  exact (And.intro ((h_atom_35168361da1cbcfb.mpr (@CanonLaw.Stage7.AlienationPermissionIntegration.diocesan_consent_without_holy_see_permission_is_insufficient c ((h_atom_08b429a98b340c21.mp h_pre_0)) ((h_atom_7fdf7a4468fbefbb.mp h_pre_1)) ((h_atom_69c229002003461f.mp h_pre_2)) ((h_atom_6c2e5d03d506bfd4.mp h_pre_3)) ((h_atom_74ad9f84ed085271.mp h_pre_4)) ((h_atom_d1d9358b5cc57fcc.mp h_pre_5)) ((h_atom_ba26edfb70d329af.mp h_pre_6)) ((h_atom_9212229f35569b91.mp h_pre_7)) ((h_atom_dbe84c8675a131c7.mp h_pre_8)) ((h_atom_b317693c523b183a.mp h_pre_9)) ((h_atom_46257640c6208325.mp h_pre_10))).1)) ((h_atom_4ed6d79f8cf0c447.mpr (@CanonLaw.Stage7.AlienationPermissionIntegration.diocesan_consent_without_holy_see_permission_is_insufficient c ((h_atom_08b429a98b340c21.mp h_pre_0)) ((h_atom_7fdf7a4468fbefbb.mp h_pre_1)) ((h_atom_69c229002003461f.mp h_pre_2)) ((h_atom_6c2e5d03d506bfd4.mp h_pre_3)) ((h_atom_74ad9f84ed085271.mp h_pre_4)) ((h_atom_d1d9358b5cc57fcc.mp h_pre_5)) ((h_atom_ba26edfb70d329af.mp h_pre_6)) ((h_atom_9212229f35569b91.mp h_pre_7)) ((h_atom_dbe84c8675a131c7.mp h_pre_8)) ((h_atom_b317693c523b183a.mp h_pre_9)) ((h_atom_46257640c6208325.mp h_pre_10))).2)))

theorem stage8_map_0445c14574a4510a
    (c : CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase)
    (atom_1db7579cb9ec082b : Prop)
    (h_atom_1db7579cb9ec082b : atom_1db7579cb9ec082b ↔ (CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase.noAlternativeProvision c = false))
    (atom_e6adab8f4c7a73d1 : Prop)
    (h_atom_e6adab8f4c7a73d1 : atom_e6adab8f4c7a73d1 ↔ (CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase.clericStatus c = true))
    (atom_52f40317edecaadf : Prop)
    (h_atom_52f40317edecaadf : atom_52f40317edecaadf ↔ (CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase.dedicatedToEcclesialMinistry c = true))
    (atom_c49a2413902c00ac : Prop)
    (h_atom_c49a2413902c00ac : atom_c49a2413902c00ac ↔ (CanonLaw.Stage7.ClergySupportIntegration.SupportInstituteDutyByCanon1274 c = false))
    (atom_712127e9e7e63534 : Prop)
    (h_atom_712127e9e7e63534 : atom_712127e9e7e63534 ↔ (CanonLaw.Stage7.ClergySupportIntegration.RemunerationRightByCanon281 c = true))
    : ((atom_1db7579cb9ec082b) → ((atom_e6adab8f4c7a73d1) → ((atom_52f40317edecaadf) → ((atom_c49a2413902c00ac) ∧ (atom_712127e9e7e63534))))) := by
  intro h_pre_0 h_pre_1 h_pre_2
  exact (And.intro ((h_atom_c49a2413902c00ac.mpr (@CanonLaw.Stage7.ClergySupportIntegration.alternative_arrangement_does_not_remove_remuneration_right c ((h_atom_1db7579cb9ec082b.mp h_pre_0)) ((h_atom_e6adab8f4c7a73d1.mp h_pre_1)) ((h_atom_52f40317edecaadf.mp h_pre_2))).1)) ((h_atom_712127e9e7e63534.mpr (@CanonLaw.Stage7.ClergySupportIntegration.alternative_arrangement_does_not_remove_remuneration_right c ((h_atom_1db7579cb9ec082b.mp h_pre_0)) ((h_atom_e6adab8f4c7a73d1.mp h_pre_1)) ((h_atom_52f40317edecaadf.mp h_pre_2))).2)))

theorem stage8_map_cb74e56214bab7bd
    (atom_22efd702d0b2047d : Prop)
    (h_atom_22efd702d0b2047d : atom_22efd702d0b2047d ↔ (CanonLaw.Stage7.ClergySupportIntegration.SupportInstituteDutyByCanon1274
    (CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase.mk (CanonLaw.Ontology.JurisdictionId.mk "diocese-3")
      (CanonLaw.Ontology.PhysicalPersonId.mk "cleric-2") (CanonLaw.Ontology.EventId.mk "support-period-1") true true
      true true) =
  true))
    (atom_25e6984dc38c5847 : Prop)
    (h_atom_25e6984dc38c5847 : atom_25e6984dc38c5847 ↔ (CanonLaw.Stage7.ClergySupportIntegration.RemunerationRightByCanon281
    (CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase.mk (CanonLaw.Ontology.JurisdictionId.mk "diocese-3")
      (CanonLaw.Ontology.PhysicalPersonId.mk "cleric-2") (CanonLaw.Ontology.EventId.mk "support-period-1") true true
      true true) =
  true))
    (atom_09dde2f634110584 : Prop)
    (h_atom_09dde2f634110584 : atom_09dde2f634110584 ↔ (CanonLaw.Stage7.ClergySupportIntegration.SocialSupportRightByCanon281
    (CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase.mk (CanonLaw.Ontology.JurisdictionId.mk "diocese-3")
      (CanonLaw.Ontology.PhysicalPersonId.mk "cleric-2") (CanonLaw.Ontology.EventId.mk "support-period-1") true true
      true true) =
  true))
    : ((atom_22efd702d0b2047d) ∧ ((atom_25e6984dc38c5847) ∧ (atom_09dde2f634110584))) := by
  exact (And.intro ((h_atom_22efd702d0b2047d.mpr (@CanonLaw.Stage7.ClergySupportIntegration.clergy_support_positive_case).1)) ((And.intro ((h_atom_25e6984dc38c5847.mpr (@CanonLaw.Stage7.ClergySupportIntegration.clergy_support_positive_case).2.1)) ((h_atom_09dde2f634110584.mpr (@CanonLaw.Stage7.ClergySupportIntegration.clergy_support_positive_case).2.2)))))

theorem stage8_map_64cb24748d6a94f7
    (c : CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase)
    (atom_9049e318c13d19cc : Prop)
    (h_atom_9049e318c13d19cc : atom_9049e318c13d19cc ↔ (CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase.noAlternativeProvision c = true))
    (atom_e6adab8f4c7a73d1 : Prop)
    (h_atom_e6adab8f4c7a73d1 : atom_e6adab8f4c7a73d1 ↔ (CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase.clericStatus c = true))
    (atom_52f40317edecaadf : Prop)
    (h_atom_52f40317edecaadf : atom_52f40317edecaadf ↔ (CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase.dedicatedToEcclesialMinistry c = true))
    (atom_8d6e243cea94a698 : Prop)
    (h_atom_8d6e243cea94a698 : atom_8d6e243cea94a698 ↔ (CanonLaw.Stage7.ClergySupportIntegration.SupportInstituteDutyByCanon1274 c = true))
    (atom_712127e9e7e63534 : Prop)
    (h_atom_712127e9e7e63534 : atom_712127e9e7e63534 ↔ (CanonLaw.Stage7.ClergySupportIntegration.RemunerationRightByCanon281 c = true))
    : ((atom_9049e318c13d19cc) → ((atom_e6adab8f4c7a73d1) → ((atom_52f40317edecaadf) → ((atom_8d6e243cea94a698) ∧ (atom_712127e9e7e63534))))) := by
  intro h_pre_0 h_pre_1 h_pre_2
  exact (And.intro ((h_atom_8d6e243cea94a698.mpr (@CanonLaw.Stage7.ClergySupportIntegration.institute_duty_and_cleric_remuneration_right_coexist c ((h_atom_9049e318c13d19cc.mp h_pre_0)) ((h_atom_e6adab8f4c7a73d1.mp h_pre_1)) ((h_atom_52f40317edecaadf.mp h_pre_2))).1)) ((h_atom_712127e9e7e63534.mpr (@CanonLaw.Stage7.ClergySupportIntegration.institute_duty_and_cleric_remuneration_right_coexist c ((h_atom_9049e318c13d19cc.mp h_pre_0)) ((h_atom_e6adab8f4c7a73d1.mp h_pre_1)) ((h_atom_52f40317edecaadf.mp h_pre_2))).2)))

theorem stage8_map_c4001f9f726cb27f
    (c : CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase)
    (atom_dfaffe424005f7e5 : Prop)
    (h_atom_dfaffe424005f7e5 : atom_dfaffe424005f7e5 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.isBishop c = false))
    (atom_47bf7fc6fb782f07 : Prop)
    (h_atom_47bf7fc6fb782f07 : atom_47bf7fc6fb782f07 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.isLocalOrdinary c = true))
    (atom_1680e93d1d8fe57b : Prop)
    (h_atom_1680e93d1d8fe57b : atom_1680e93d1d8fe57b ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.churchHabituallyOpen c = true))
    (atom_e7a805ae21aae1da : Prop)
    (h_atom_e7a805ae21aae1da : atom_e7a805ae21aae1da ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.SeminaryTaxCompetenceByCanon264 c = false))
    (atom_7e44dc96deaa6cd9 : Prop)
    (h_atom_7e44dc96deaa6cd9 : atom_7e44dc96deaa6cd9 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.SpecialCollectionCompetenceByCanon1266 c = true))
    : ((atom_dfaffe424005f7e5) → ((atom_47bf7fc6fb782f07) → ((atom_1680e93d1d8fe57b) → ((atom_e7a805ae21aae1da) ∧ (atom_7e44dc96deaa6cd9))))) := by
  intro h_pre_0 h_pre_1 h_pre_2
  exact (And.intro ((h_atom_e7a805ae21aae1da.mpr (@CanonLaw.Stage7.CollectionCompetenceIntegration.collection_competence_does_not_imply_seminary_tax_need c ((h_atom_dfaffe424005f7e5.mp h_pre_0)) ((h_atom_47bf7fc6fb782f07.mp h_pre_1)) ((h_atom_1680e93d1d8fe57b.mp h_pre_2))).1)) ((h_atom_7e44dc96deaa6cd9.mpr (@CanonLaw.Stage7.CollectionCompetenceIntegration.collection_competence_does_not_imply_seminary_tax_need c ((h_atom_dfaffe424005f7e5.mp h_pre_0)) ((h_atom_47bf7fc6fb782f07.mp h_pre_1)) ((h_atom_1680e93d1d8fe57b.mp h_pre_2))).2)))

theorem stage8_map_6d77b45daa73d53d
    (atom_426f9d92356a48fb : Prop)
    (h_atom_426f9d92356a48fb : atom_426f9d92356a48fb ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.SeminaryTaxCompetenceByCanon264
    (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "ordinary-1") (CanonLaw.Ontology.JuridicPersonId.mk "seminary-2")
      (CanonLaw.Ontology.JuridicPersonId.mk "church-2") (CanonLaw.Ontology.EventId.mk "collection-event-1") true true
      true true true true) =
  true))
    (atom_453c00b6a0f29871 : Prop)
    (h_atom_453c00b6a0f29871 : atom_453c00b6a0f29871 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.SpecialCollectionCompetenceByCanon1266
    (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "ordinary-1") (CanonLaw.Ontology.JuridicPersonId.mk "seminary-2")
      (CanonLaw.Ontology.JuridicPersonId.mk "church-2") (CanonLaw.Ontology.EventId.mk "collection-event-1") true true
      true true true true) =
  true))
    (atom_438490955f9bbeed : Prop)
    (h_atom_438490955f9bbeed : atom_438490955f9bbeed ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionRemittanceDutyByCanon1266
    (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "ordinary-1") (CanonLaw.Ontology.JuridicPersonId.mk "seminary-2")
      (CanonLaw.Ontology.JuridicPersonId.mk "church-2") (CanonLaw.Ontology.EventId.mk "collection-event-1") true true
      true true true true) =
  true))
    : ((atom_426f9d92356a48fb) ∧ ((atom_453c00b6a0f29871) ∧ (atom_438490955f9bbeed))) := by
  exact (And.intro ((h_atom_426f9d92356a48fb.mpr (@CanonLaw.Stage7.CollectionCompetenceIntegration.collection_competence_positive_case).1)) ((And.intro ((h_atom_453c00b6a0f29871.mpr (@CanonLaw.Stage7.CollectionCompetenceIntegration.collection_competence_positive_case).2.1)) ((h_atom_438490955f9bbeed.mpr (@CanonLaw.Stage7.CollectionCompetenceIntegration.collection_competence_positive_case).2.2)))))

theorem stage8_map_dc5e1d8068cb0e37
    (c : CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase)
    (atom_e7b0ef439caaa0a0 : Prop)
    (h_atom_e7b0ef439caaa0a0 : atom_e7b0ef439caaa0a0 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.isBishop c = true))
    (atom_0ef97bea5228018c : Prop)
    (h_atom_0ef97bea5228018c : atom_0ef97bea5228018c ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.seminaryInOwnDiocese c = true))
    (atom_7507d8837a468e69 : Prop)
    (h_atom_7507d8837a468e69 : atom_7507d8837a468e69 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.seminaryNeedsTax c = true))
    (atom_47bf7fc6fb782f07 : Prop)
    (h_atom_47bf7fc6fb782f07 : atom_47bf7fc6fb782f07 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.isLocalOrdinary c = true))
    (atom_1680e93d1d8fe57b : Prop)
    (h_atom_1680e93d1d8fe57b : atom_1680e93d1d8fe57b ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.churchHabituallyOpen c = true))
    (atom_169eb7870ee2dbaf : Prop)
    (h_atom_169eb7870ee2dbaf : atom_169eb7870ee2dbaf ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.specialCollectionOrdered c = true))
    (atom_105d4c666203b895 : Prop)
    (h_atom_105d4c666203b895 : atom_105d4c666203b895 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.SeminaryTaxCompetenceByCanon264 c = true))
    (atom_7e44dc96deaa6cd9 : Prop)
    (h_atom_7e44dc96deaa6cd9 : atom_7e44dc96deaa6cd9 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.SpecialCollectionCompetenceByCanon1266 c = true))
    (atom_18082ef3ba12678d : Prop)
    (h_atom_18082ef3ba12678d : atom_18082ef3ba12678d ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionRemittanceDutyByCanon1266 c = true))
    : ((atom_e7b0ef439caaa0a0) → ((atom_0ef97bea5228018c) → ((atom_7507d8837a468e69) → ((atom_47bf7fc6fb782f07) → ((atom_1680e93d1d8fe57b) → ((atom_169eb7870ee2dbaf) → ((atom_105d4c666203b895) ∧ ((atom_7e44dc96deaa6cd9) ∧ (atom_18082ef3ba12678d))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5
  exact (And.intro ((h_atom_105d4c666203b895.mpr (@CanonLaw.Stage7.CollectionCompetenceIntegration.distinct_competences_and_remittance_route c ((h_atom_e7b0ef439caaa0a0.mp h_pre_0)) ((h_atom_0ef97bea5228018c.mp h_pre_1)) ((h_atom_7507d8837a468e69.mp h_pre_2)) ((h_atom_47bf7fc6fb782f07.mp h_pre_3)) ((h_atom_1680e93d1d8fe57b.mp h_pre_4)) ((h_atom_169eb7870ee2dbaf.mp h_pre_5))).1)) ((And.intro ((h_atom_7e44dc96deaa6cd9.mpr (@CanonLaw.Stage7.CollectionCompetenceIntegration.distinct_competences_and_remittance_route c ((h_atom_e7b0ef439caaa0a0.mp h_pre_0)) ((h_atom_0ef97bea5228018c.mp h_pre_1)) ((h_atom_7507d8837a468e69.mp h_pre_2)) ((h_atom_47bf7fc6fb782f07.mp h_pre_3)) ((h_atom_1680e93d1d8fe57b.mp h_pre_4)) ((h_atom_169eb7870ee2dbaf.mp h_pre_5))).2.1)) ((h_atom_18082ef3ba12678d.mpr (@CanonLaw.Stage7.CollectionCompetenceIntegration.distinct_competences_and_remittance_route c ((h_atom_e7b0ef439caaa0a0.mp h_pre_0)) ((h_atom_0ef97bea5228018c.mp h_pre_1)) ((h_atom_7507d8837a468e69.mp h_pre_2)) ((h_atom_47bf7fc6fb782f07.mp h_pre_3)) ((h_atom_1680e93d1d8fe57b.mp h_pre_4)) ((h_atom_169eb7870ee2dbaf.mp h_pre_5))).2.2)))))

theorem stage8_map_4f9d8b8e753b6e6c
    (c : CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase)
    (atom_e7b0ef439caaa0a0 : Prop)
    (h_atom_e7b0ef439caaa0a0 : atom_e7b0ef439caaa0a0 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.isBishop c = true))
    (atom_0ef97bea5228018c : Prop)
    (h_atom_0ef97bea5228018c : atom_0ef97bea5228018c ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.seminaryInOwnDiocese c = true))
    (atom_7507d8837a468e69 : Prop)
    (h_atom_7507d8837a468e69 : atom_7507d8837a468e69 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.seminaryNeedsTax c = true))
    (atom_47bf7fc6fb782f07 : Prop)
    (h_atom_47bf7fc6fb782f07 : atom_47bf7fc6fb782f07 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.isLocalOrdinary c = true))
    (atom_a3fdf6512c569e86 : Prop)
    (h_atom_a3fdf6512c569e86 : atom_a3fdf6512c569e86 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase.churchHabituallyOpen c = false))
    (atom_105d4c666203b895 : Prop)
    (h_atom_105d4c666203b895 : atom_105d4c666203b895 ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.SeminaryTaxCompetenceByCanon264 c = true))
    (atom_a9a8ae91b988ea3a : Prop)
    (h_atom_a9a8ae91b988ea3a : atom_a9a8ae91b988ea3a ↔ (CanonLaw.Stage7.CollectionCompetenceIntegration.SpecialCollectionCompetenceByCanon1266 c = false))
    : ((atom_e7b0ef439caaa0a0) → ((atom_0ef97bea5228018c) → ((atom_7507d8837a468e69) → ((atom_47bf7fc6fb782f07) → ((atom_a3fdf6512c569e86) → ((atom_105d4c666203b895) ∧ (atom_a9a8ae91b988ea3a))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4
  exact (And.intro ((h_atom_105d4c666203b895.mpr (@CanonLaw.Stage7.CollectionCompetenceIntegration.seminary_tax_power_does_not_supply_collection_competence c ((h_atom_e7b0ef439caaa0a0.mp h_pre_0)) ((h_atom_0ef97bea5228018c.mp h_pre_1)) ((h_atom_7507d8837a468e69.mp h_pre_2)) ((h_atom_47bf7fc6fb782f07.mp h_pre_3)) ((h_atom_a3fdf6512c569e86.mp h_pre_4))).1)) ((h_atom_a9a8ae91b988ea3a.mpr (@CanonLaw.Stage7.CollectionCompetenceIntegration.seminary_tax_power_does_not_supply_collection_competence c ((h_atom_e7b0ef439caaa0a0.mp h_pre_0)) ((h_atom_0ef97bea5228018c.mp h_pre_1)) ((h_atom_7507d8837a468e69.mp h_pre_2)) ((h_atom_47bf7fc6fb782f07.mp h_pre_3)) ((h_atom_a3fdf6512c569e86.mp h_pre_4))).2)))

theorem stage8_map_e7d0ea130f20fd9a
    (atom_35fc37046157ec00 : Prop)
    (h_atom_35fc37046157ec00 : atom_35fc37046157ec00 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon895Subject
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1") (CanonLaw.Ontology.EventId.mk "confirmation-event-1")
      (CanonLaw.Ontology.EventId.mk "confirmation-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1") true true true) =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon535RecordedSubject
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1") (CanonLaw.Ontology.EventId.mk "confirmation-event-1")
      (CanonLaw.Ontology.EventId.mk "confirmation-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1") true true true)))
    (atom_28949684a5666b24 : Prop)
    (h_atom_28949684a5666b24 : atom_28949684a5666b24 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon895ConfirmationEvent
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1") (CanonLaw.Ontology.EventId.mk "confirmation-event-1")
      (CanonLaw.Ontology.EventId.mk "confirmation-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1") true true true) =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon535RecordedEvent
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1") (CanonLaw.Ontology.EventId.mk "confirmation-event-1")
      (CanonLaw.Ontology.EventId.mk "confirmation-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1") true true true)))
    (atom_1bb1be895ce7350b : Prop)
    (h_atom_1bb1be895ce7350b : atom_1bb1be895ce7350b ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon895BaptismParish
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1") (CanonLaw.Ontology.EventId.mk "confirmation-event-1")
      (CanonLaw.Ontology.EventId.mk "confirmation-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1") true true true) =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon535RegisterParish
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1") (CanonLaw.Ontology.EventId.mk "confirmation-event-1")
      (CanonLaw.Ontology.EventId.mk "confirmation-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1") true true true)))
    (atom_12deb24ffbcc8f32 : Prop)
    (h_atom_12deb24ffbcc8f32 : atom_12deb24ffbcc8f32 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.NoticeForBaptismAnnotationByCanon895
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1") (CanonLaw.Ontology.EventId.mk "confirmation-event-1")
      (CanonLaw.Ontology.EventId.mk "confirmation-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1") true true true) =
  true))
    (atom_b78a317f3f0b2d5a : Prop)
    (h_atom_b78a317f3f0b2d5a : atom_b78a317f3f0b2d5a ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.BaptismStatusEntryDutyByCanon535
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-confirmed-1") (CanonLaw.Ontology.EventId.mk "confirmation-event-1")
      (CanonLaw.Ontology.EventId.mk "confirmation-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-1") true true true) =
  true))
    : ((atom_35fc37046157ec00) ∧ ((atom_28949684a5666b24) ∧ ((atom_1bb1be895ce7350b) ∧ ((atom_12deb24ffbcc8f32) ∧ (atom_b78a317f3f0b2d5a))))) := by
  exact (And.intro ((h_atom_35fc37046157ec00.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.confirmation_register_positive_case).1)) ((And.intro ((h_atom_28949684a5666b24.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.confirmation_register_positive_case).2.1)) ((And.intro ((h_atom_1bb1be895ce7350b.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.confirmation_register_positive_case).2.2.1)) ((And.intro ((h_atom_12deb24ffbcc8f32.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.confirmation_register_positive_case).2.2.2.1)) ((h_atom_b78a317f3f0b2d5a.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.confirmation_register_positive_case).2.2.2.2)))))))))

theorem stage8_map_39fd7743c9ad2a8b
    (c : CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase)
    (atom_09aae3f179771d3a : Prop)
    (h_atom_09aae3f179771d3a : atom_09aae3f179771d3a ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon895Subject c =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon535RecordedSubject c))
    (atom_a2d52857a6e3228d : Prop)
    (h_atom_a2d52857a6e3228d : atom_a2d52857a6e3228d ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon895ConfirmationEvent c =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon535RecordedEvent c))
    (atom_07bec6d7f9468ec9 : Prop)
    (h_atom_07bec6d7f9468ec9 : atom_07bec6d7f9468ec9 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon895BaptismParish c =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon535RegisterParish c))
    (atom_2ecf0c8dbb385812 : Prop)
    (h_atom_2ecf0c8dbb385812 : atom_2ecf0c8dbb385812 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.confirmationRecorded c = true))
    (atom_6bf9e097e3a70e52 : Prop)
    (h_atom_6bf9e097e3a70e52 : atom_6bf9e097e3a70e52 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.baptismParishIdentified c = true))
    (atom_f4cf179be4ebc45c : Prop)
    (h_atom_f4cf179be4ebc45c : atom_f4cf179be4ebc45c ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.baptismRegisterAvailable c = true))
    (atom_bf706bf01ad89285 : Prop)
    (h_atom_bf706bf01ad89285 : atom_bf706bf01ad89285 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.NoticeForBaptismAnnotationByCanon895 c = true))
    (atom_fa9f817355ea596d : Prop)
    (h_atom_fa9f817355ea596d : atom_fa9f817355ea596d ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.BaptismStatusEntryDutyByCanon535 c = true))
    : ((atom_09aae3f179771d3a) → ((atom_a2d52857a6e3228d) → ((atom_07bec6d7f9468ec9) → ((atom_2ecf0c8dbb385812) → ((atom_6bf9e097e3a70e52) → ((atom_f4cf179be4ebc45c) → ((atom_09aae3f179771d3a) ∧ ((atom_a2d52857a6e3228d) ∧ ((atom_07bec6d7f9468ec9) ∧ ((atom_bf706bf01ad89285) ∧ (atom_fa9f817355ea596d))))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5
  exact (And.intro ((h_atom_09aae3f179771d3a.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_and_baptism_register_entry_compose c ((h_atom_09aae3f179771d3a.mp h_pre_0)) ((h_atom_a2d52857a6e3228d.mp h_pre_1)) ((h_atom_07bec6d7f9468ec9.mp h_pre_2)) ((h_atom_2ecf0c8dbb385812.mp h_pre_3)) ((h_atom_6bf9e097e3a70e52.mp h_pre_4)) ((h_atom_f4cf179be4ebc45c.mp h_pre_5))).1)) ((And.intro ((h_atom_a2d52857a6e3228d.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_and_baptism_register_entry_compose c ((h_atom_09aae3f179771d3a.mp h_pre_0)) ((h_atom_a2d52857a6e3228d.mp h_pre_1)) ((h_atom_07bec6d7f9468ec9.mp h_pre_2)) ((h_atom_2ecf0c8dbb385812.mp h_pre_3)) ((h_atom_6bf9e097e3a70e52.mp h_pre_4)) ((h_atom_f4cf179be4ebc45c.mp h_pre_5))).2.1)) ((And.intro ((h_atom_07bec6d7f9468ec9.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_and_baptism_register_entry_compose c ((h_atom_09aae3f179771d3a.mp h_pre_0)) ((h_atom_a2d52857a6e3228d.mp h_pre_1)) ((h_atom_07bec6d7f9468ec9.mp h_pre_2)) ((h_atom_2ecf0c8dbb385812.mp h_pre_3)) ((h_atom_6bf9e097e3a70e52.mp h_pre_4)) ((h_atom_f4cf179be4ebc45c.mp h_pre_5))).2.2.1)) ((And.intro ((h_atom_bf706bf01ad89285.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_and_baptism_register_entry_compose c ((h_atom_09aae3f179771d3a.mp h_pre_0)) ((h_atom_a2d52857a6e3228d.mp h_pre_1)) ((h_atom_07bec6d7f9468ec9.mp h_pre_2)) ((h_atom_2ecf0c8dbb385812.mp h_pre_3)) ((h_atom_6bf9e097e3a70e52.mp h_pre_4)) ((h_atom_f4cf179be4ebc45c.mp h_pre_5))).2.2.2.1)) ((h_atom_fa9f817355ea596d.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_and_baptism_register_entry_compose c ((h_atom_09aae3f179771d3a.mp h_pre_0)) ((h_atom_a2d52857a6e3228d.mp h_pre_1)) ((h_atom_07bec6d7f9468ec9.mp h_pre_2)) ((h_atom_2ecf0c8dbb385812.mp h_pre_3)) ((h_atom_6bf9e097e3a70e52.mp h_pre_4)) ((h_atom_f4cf179be4ebc45c.mp h_pre_5))).2.2.2.2)))))))))

theorem stage8_map_7124d3f47575ac31
    (c : CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase)
    (atom_09aae3f179771d3a : Prop)
    (h_atom_09aae3f179771d3a : atom_09aae3f179771d3a ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon895Subject c =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon535RecordedSubject c))
    (atom_a2d52857a6e3228d : Prop)
    (h_atom_a2d52857a6e3228d : atom_a2d52857a6e3228d ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon895ConfirmationEvent c =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon535RecordedEvent c))
    (atom_07bec6d7f9468ec9 : Prop)
    (h_atom_07bec6d7f9468ec9 : atom_07bec6d7f9468ec9 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon895BaptismParish c =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.canon535RegisterParish c))
    (atom_2ecf0c8dbb385812 : Prop)
    (h_atom_2ecf0c8dbb385812 : atom_2ecf0c8dbb385812 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.confirmationRecorded c = true))
    (atom_6bf9e097e3a70e52 : Prop)
    (h_atom_6bf9e097e3a70e52 : atom_6bf9e097e3a70e52 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.baptismParishIdentified c = true))
    (atom_fc6f69f16699289e : Prop)
    (h_atom_fc6f69f16699289e : atom_fc6f69f16699289e ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase.baptismRegisterAvailable c = false))
    (atom_bf706bf01ad89285 : Prop)
    (h_atom_bf706bf01ad89285 : atom_bf706bf01ad89285 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.NoticeForBaptismAnnotationByCanon895 c = true))
    (atom_8fa99d9508ec3481 : Prop)
    (h_atom_8fa99d9508ec3481 : atom_8fa99d9508ec3481 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.BaptismStatusEntryDutyByCanon535 c = false))
    : ((atom_09aae3f179771d3a) → ((atom_a2d52857a6e3228d) → ((atom_07bec6d7f9468ec9) → ((atom_2ecf0c8dbb385812) → ((atom_6bf9e097e3a70e52) → ((atom_fc6f69f16699289e) → ((atom_09aae3f179771d3a) ∧ ((atom_a2d52857a6e3228d) ∧ ((atom_07bec6d7f9468ec9) ∧ ((atom_bf706bf01ad89285) ∧ (atom_8fa99d9508ec3481))))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5
  exact (And.intro ((h_atom_09aae3f179771d3a.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_without_available_register_does_not_establish_entry c ((h_atom_09aae3f179771d3a.mp h_pre_0)) ((h_atom_a2d52857a6e3228d.mp h_pre_1)) ((h_atom_07bec6d7f9468ec9.mp h_pre_2)) ((h_atom_2ecf0c8dbb385812.mp h_pre_3)) ((h_atom_6bf9e097e3a70e52.mp h_pre_4)) ((h_atom_fc6f69f16699289e.mp h_pre_5))).1)) ((And.intro ((h_atom_a2d52857a6e3228d.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_without_available_register_does_not_establish_entry c ((h_atom_09aae3f179771d3a.mp h_pre_0)) ((h_atom_a2d52857a6e3228d.mp h_pre_1)) ((h_atom_07bec6d7f9468ec9.mp h_pre_2)) ((h_atom_2ecf0c8dbb385812.mp h_pre_3)) ((h_atom_6bf9e097e3a70e52.mp h_pre_4)) ((h_atom_fc6f69f16699289e.mp h_pre_5))).2.1)) ((And.intro ((h_atom_07bec6d7f9468ec9.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_without_available_register_does_not_establish_entry c ((h_atom_09aae3f179771d3a.mp h_pre_0)) ((h_atom_a2d52857a6e3228d.mp h_pre_1)) ((h_atom_07bec6d7f9468ec9.mp h_pre_2)) ((h_atom_2ecf0c8dbb385812.mp h_pre_3)) ((h_atom_6bf9e097e3a70e52.mp h_pre_4)) ((h_atom_fc6f69f16699289e.mp h_pre_5))).2.2.1)) ((And.intro ((h_atom_bf706bf01ad89285.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_without_available_register_does_not_establish_entry c ((h_atom_09aae3f179771d3a.mp h_pre_0)) ((h_atom_a2d52857a6e3228d.mp h_pre_1)) ((h_atom_07bec6d7f9468ec9.mp h_pre_2)) ((h_atom_2ecf0c8dbb385812.mp h_pre_3)) ((h_atom_6bf9e097e3a70e52.mp h_pre_4)) ((h_atom_fc6f69f16699289e.mp h_pre_5))).2.2.2.1)) ((h_atom_8fa99d9508ec3481.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_without_available_register_does_not_establish_entry c ((h_atom_09aae3f179771d3a.mp h_pre_0)) ((h_atom_a2d52857a6e3228d.mp h_pre_1)) ((h_atom_07bec6d7f9468ec9.mp h_pre_2)) ((h_atom_2ecf0c8dbb385812.mp h_pre_3)) ((h_atom_6bf9e097e3a70e52.mp h_pre_4)) ((h_atom_fc6f69f16699289e.mp h_pre_5))).2.2.2.2)))))))))

theorem stage8_map_6bf101f23da24628
    (c : CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase)
    (atom_6afecc6eb3b57978 : Prop)
    (h_atom_6afecc6eb3b57978 : atom_6afecc6eb3b57978 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon1054Subject c =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon535RecordedSubject c))
    (atom_29f5854dd3ca0c1f : Prop)
    (h_atom_29f5854dd3ca0c1f : atom_29f5854dd3ca0c1f ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon1054OrdinationEvent c =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon535RecordedEvent c))
    (atom_f31e65fbb68ea6ac : Prop)
    (h_atom_f31e65fbb68ea6ac : atom_f31e65fbb68ea6ac ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon1054BaptismParish c =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon535RegisterParish c))
    (atom_cfcb52d9b2530d74 : Prop)
    (h_atom_cfcb52d9b2530d74 : atom_cfcb52d9b2530d74 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.ordinationConferred c = true))
    (atom_62805b714b013897 : Prop)
    (h_atom_62805b714b013897 : atom_62805b714b013897 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.baptismParishKnown c = true))
    (atom_2a1fa9d56f6785bc : Prop)
    (h_atom_2a1fa9d56f6785bc : atom_2a1fa9d56f6785bc ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.baptismRegisterAvailable c = true))
    (atom_64bef6769842da83 : Prop)
    (h_atom_64bef6769842da83 : atom_64bef6769842da83 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.NoticeForBaptismAnnotationByCanon1054 c = true))
    (atom_0535abba0cf43a04 : Prop)
    (h_atom_0535abba0cf43a04 : atom_0535abba0cf43a04 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationEntryDutyByCanon535 c = true))
    : ((atom_6afecc6eb3b57978) → ((atom_29f5854dd3ca0c1f) → ((atom_f31e65fbb68ea6ac) → ((atom_cfcb52d9b2530d74) → ((atom_62805b714b013897) → ((atom_2a1fa9d56f6785bc) → ((atom_6afecc6eb3b57978) ∧ ((atom_29f5854dd3ca0c1f) ∧ ((atom_f31e65fbb68ea6ac) ∧ ((atom_64bef6769842da83) ∧ (atom_0535abba0cf43a04))))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5
  exact (And.intro ((h_atom_6afecc6eb3b57978.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_and_baptism_register_entry_compose c ((h_atom_6afecc6eb3b57978.mp h_pre_0)) ((h_atom_29f5854dd3ca0c1f.mp h_pre_1)) ((h_atom_f31e65fbb68ea6ac.mp h_pre_2)) ((h_atom_cfcb52d9b2530d74.mp h_pre_3)) ((h_atom_62805b714b013897.mp h_pre_4)) ((h_atom_2a1fa9d56f6785bc.mp h_pre_5))).1)) ((And.intro ((h_atom_29f5854dd3ca0c1f.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_and_baptism_register_entry_compose c ((h_atom_6afecc6eb3b57978.mp h_pre_0)) ((h_atom_29f5854dd3ca0c1f.mp h_pre_1)) ((h_atom_f31e65fbb68ea6ac.mp h_pre_2)) ((h_atom_cfcb52d9b2530d74.mp h_pre_3)) ((h_atom_62805b714b013897.mp h_pre_4)) ((h_atom_2a1fa9d56f6785bc.mp h_pre_5))).2.1)) ((And.intro ((h_atom_f31e65fbb68ea6ac.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_and_baptism_register_entry_compose c ((h_atom_6afecc6eb3b57978.mp h_pre_0)) ((h_atom_29f5854dd3ca0c1f.mp h_pre_1)) ((h_atom_f31e65fbb68ea6ac.mp h_pre_2)) ((h_atom_cfcb52d9b2530d74.mp h_pre_3)) ((h_atom_62805b714b013897.mp h_pre_4)) ((h_atom_2a1fa9d56f6785bc.mp h_pre_5))).2.2.1)) ((And.intro ((h_atom_64bef6769842da83.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_and_baptism_register_entry_compose c ((h_atom_6afecc6eb3b57978.mp h_pre_0)) ((h_atom_29f5854dd3ca0c1f.mp h_pre_1)) ((h_atom_f31e65fbb68ea6ac.mp h_pre_2)) ((h_atom_cfcb52d9b2530d74.mp h_pre_3)) ((h_atom_62805b714b013897.mp h_pre_4)) ((h_atom_2a1fa9d56f6785bc.mp h_pre_5))).2.2.2.1)) ((h_atom_0535abba0cf43a04.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_and_baptism_register_entry_compose c ((h_atom_6afecc6eb3b57978.mp h_pre_0)) ((h_atom_29f5854dd3ca0c1f.mp h_pre_1)) ((h_atom_f31e65fbb68ea6ac.mp h_pre_2)) ((h_atom_cfcb52d9b2530d74.mp h_pre_3)) ((h_atom_62805b714b013897.mp h_pre_4)) ((h_atom_2a1fa9d56f6785bc.mp h_pre_5))).2.2.2.2)))))))))

theorem stage8_map_22cbc4cd1f486f79
    (c : CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase)
    (atom_6afecc6eb3b57978 : Prop)
    (h_atom_6afecc6eb3b57978 : atom_6afecc6eb3b57978 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon1054Subject c =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon535RecordedSubject c))
    (atom_29f5854dd3ca0c1f : Prop)
    (h_atom_29f5854dd3ca0c1f : atom_29f5854dd3ca0c1f ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon1054OrdinationEvent c =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon535RecordedEvent c))
    (atom_f31e65fbb68ea6ac : Prop)
    (h_atom_f31e65fbb68ea6ac : atom_f31e65fbb68ea6ac ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon1054BaptismParish c =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon535RegisterParish c))
    (atom_cfcb52d9b2530d74 : Prop)
    (h_atom_cfcb52d9b2530d74 : atom_cfcb52d9b2530d74 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.ordinationConferred c = true))
    (atom_62805b714b013897 : Prop)
    (h_atom_62805b714b013897 : atom_62805b714b013897 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.baptismParishKnown c = true))
    (atom_88f01202ddb0d198 : Prop)
    (h_atom_88f01202ddb0d198 : atom_88f01202ddb0d198 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.baptismRegisterAvailable c = false))
    (atom_64bef6769842da83 : Prop)
    (h_atom_64bef6769842da83 : atom_64bef6769842da83 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.NoticeForBaptismAnnotationByCanon1054 c = true))
    (atom_1aa5f45fa673bc4b : Prop)
    (h_atom_1aa5f45fa673bc4b : atom_1aa5f45fa673bc4b ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationEntryDutyByCanon535 c = false))
    : ((atom_6afecc6eb3b57978) → ((atom_29f5854dd3ca0c1f) → ((atom_f31e65fbb68ea6ac) → ((atom_cfcb52d9b2530d74) → ((atom_62805b714b013897) → ((atom_88f01202ddb0d198) → ((atom_6afecc6eb3b57978) ∧ ((atom_29f5854dd3ca0c1f) ∧ ((atom_f31e65fbb68ea6ac) ∧ ((atom_64bef6769842da83) ∧ (atom_1aa5f45fa673bc4b))))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5
  exact (And.intro ((h_atom_6afecc6eb3b57978.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_without_register_does_not_establish_entry c ((h_atom_6afecc6eb3b57978.mp h_pre_0)) ((h_atom_29f5854dd3ca0c1f.mp h_pre_1)) ((h_atom_f31e65fbb68ea6ac.mp h_pre_2)) ((h_atom_cfcb52d9b2530d74.mp h_pre_3)) ((h_atom_62805b714b013897.mp h_pre_4)) ((h_atom_88f01202ddb0d198.mp h_pre_5))).1)) ((And.intro ((h_atom_29f5854dd3ca0c1f.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_without_register_does_not_establish_entry c ((h_atom_6afecc6eb3b57978.mp h_pre_0)) ((h_atom_29f5854dd3ca0c1f.mp h_pre_1)) ((h_atom_f31e65fbb68ea6ac.mp h_pre_2)) ((h_atom_cfcb52d9b2530d74.mp h_pre_3)) ((h_atom_62805b714b013897.mp h_pre_4)) ((h_atom_88f01202ddb0d198.mp h_pre_5))).2.1)) ((And.intro ((h_atom_f31e65fbb68ea6ac.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_without_register_does_not_establish_entry c ((h_atom_6afecc6eb3b57978.mp h_pre_0)) ((h_atom_29f5854dd3ca0c1f.mp h_pre_1)) ((h_atom_f31e65fbb68ea6ac.mp h_pre_2)) ((h_atom_cfcb52d9b2530d74.mp h_pre_3)) ((h_atom_62805b714b013897.mp h_pre_4)) ((h_atom_88f01202ddb0d198.mp h_pre_5))).2.2.1)) ((And.intro ((h_atom_64bef6769842da83.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_without_register_does_not_establish_entry c ((h_atom_6afecc6eb3b57978.mp h_pre_0)) ((h_atom_29f5854dd3ca0c1f.mp h_pre_1)) ((h_atom_f31e65fbb68ea6ac.mp h_pre_2)) ((h_atom_cfcb52d9b2530d74.mp h_pre_3)) ((h_atom_62805b714b013897.mp h_pre_4)) ((h_atom_88f01202ddb0d198.mp h_pre_5))).2.2.2.1)) ((h_atom_1aa5f45fa673bc4b.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_without_register_does_not_establish_entry c ((h_atom_6afecc6eb3b57978.mp h_pre_0)) ((h_atom_29f5854dd3ca0c1f.mp h_pre_1)) ((h_atom_f31e65fbb68ea6ac.mp h_pre_2)) ((h_atom_cfcb52d9b2530d74.mp h_pre_3)) ((h_atom_62805b714b013897.mp h_pre_4)) ((h_atom_88f01202ddb0d198.mp h_pre_5))).2.2.2.2)))))))))

theorem stage8_map_ec02b13f2e8acfcc
    (atom_6072a68da5cc7564 : Prop)
    (h_atom_6072a68da5cc7564 : atom_6072a68da5cc7564 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon1054Subject
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1") (CanonLaw.Ontology.EventId.mk "ordination-event-1")
      (CanonLaw.Ontology.EventId.mk "ordination-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2") true true true) =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon535RecordedSubject
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1") (CanonLaw.Ontology.EventId.mk "ordination-event-1")
      (CanonLaw.Ontology.EventId.mk "ordination-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2") true true true)))
    (atom_97138a723475d2ac : Prop)
    (h_atom_97138a723475d2ac : atom_97138a723475d2ac ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon1054OrdinationEvent
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1") (CanonLaw.Ontology.EventId.mk "ordination-event-1")
      (CanonLaw.Ontology.EventId.mk "ordination-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2") true true true) =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon535RecordedEvent
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1") (CanonLaw.Ontology.EventId.mk "ordination-event-1")
      (CanonLaw.Ontology.EventId.mk "ordination-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2") true true true)))
    (atom_d1ef99f4cde0a657 : Prop)
    (h_atom_d1ef99f4cde0a657 : atom_d1ef99f4cde0a657 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon1054BaptismParish
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1") (CanonLaw.Ontology.EventId.mk "ordination-event-1")
      (CanonLaw.Ontology.EventId.mk "ordination-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2") true true true) =
  CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.canon535RegisterParish
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1") (CanonLaw.Ontology.EventId.mk "ordination-event-1")
      (CanonLaw.Ontology.EventId.mk "ordination-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2") true true true)))
    (atom_ac97f06e02d652a1 : Prop)
    (h_atom_ac97f06e02d652a1 : atom_ac97f06e02d652a1 ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.NoticeForBaptismAnnotationByCanon1054
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1") (CanonLaw.Ontology.EventId.mk "ordination-event-1")
      (CanonLaw.Ontology.EventId.mk "ordination-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2") true true true) =
  true))
    (atom_61c1b072486ef6ec : Prop)
    (h_atom_61c1b072486ef6ec : atom_61c1b072486ef6ec ↔ (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationEntryDutyByCanon535
    (CanonLaw.Stage7.ConfirmationRegisterIntegration.OrdinationRegisterCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-ordained-1") (CanonLaw.Ontology.EventId.mk "ordination-event-1")
      (CanonLaw.Ontology.EventId.mk "ordination-event-1") (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2")
      (CanonLaw.Ontology.JurisdictionId.mk "baptism-parish-2") true true true) =
  true))
    : ((atom_6072a68da5cc7564) ∧ ((atom_97138a723475d2ac) ∧ ((atom_d1ef99f4cde0a657) ∧ ((atom_ac97f06e02d652a1) ∧ (atom_61c1b072486ef6ec))))) := by
  exact (And.intro ((h_atom_6072a68da5cc7564.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_register_positive_case).1)) ((And.intro ((h_atom_97138a723475d2ac.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_register_positive_case).2.1)) ((And.intro ((h_atom_d1ef99f4cde0a657.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_register_positive_case).2.2.1)) ((And.intro ((h_atom_ac97f06e02d652a1.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_register_positive_case).2.2.2.1)) ((h_atom_61c1b072486ef6ec.mpr (@CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_register_positive_case).2.2.2.2)))))))))

theorem stage8_map_4f5d107b1cd90cf0
    (c : CanonLaw.Stage7.ConsentProcedureIntegration.ConsentProcedureCase)
    (atom_7d5f77b4569f957c : Prop)
    (h_atom_7d5f77b4569f957c : atom_7d5f77b4569f957c ↔ (CanonLaw.Stage7.ConsentProcedureIntegration.ConsentProcedureCase.actRequiresConsent c = true))
    (atom_f3e1b3d3ff276cb1 : Prop)
    (h_atom_f3e1b3d3ff276cb1 : atom_f3e1b3d3ff276cb1 ↔ (CanonLaw.Stage7.ConsentProcedureIntegration.ConsentProcedureCase.consentRequiredByCanon127 c = true))
    (atom_0c35b900390568d1 : Prop)
    (h_atom_0c35b900390568d1 : atom_0c35b900390568d1 ↔ (CanonLaw.Stage7.ConsentProcedureIntegration.ConsentProcedureCase.absoluteMajorityPresent c = false))
    (atom_8856ade6ad12768e : Prop)
    (h_atom_8856ade6ad12768e : atom_8856ade6ad12768e ↔ (CanonLaw.Stage7.ConsentProcedureIntegration.ConsentObtainedByCanon127 c = false))
    (atom_a5f6544092f204b3 : Prop)
    (h_atom_a5f6544092f204b3 : atom_a5f6544092f204b3 ↔ (CanonLaw.Stage7.ConsentProcedureIntegration.ConsentConditionByCanon627 c = false))
    : ((atom_7d5f77b4569f957c) → ((atom_f3e1b3d3ff276cb1) → ((atom_0c35b900390568d1) → ((atom_8856ade6ad12768e) ∧ (atom_a5f6544092f204b3))))) := by
  intro h_pre_0 h_pre_1 h_pre_2
  exact (And.intro ((h_atom_8856ade6ad12768e.mpr (@CanonLaw.Stage7.ConsentProcedureIntegration.absent_majority_blocks_dependent_consent_condition c ((h_atom_7d5f77b4569f957c.mp h_pre_0)) ((h_atom_f3e1b3d3ff276cb1.mp h_pre_1)) ((h_atom_0c35b900390568d1.mp h_pre_2))).1)) ((h_atom_a5f6544092f204b3.mpr (@CanonLaw.Stage7.ConsentProcedureIntegration.absent_majority_blocks_dependent_consent_condition c ((h_atom_7d5f77b4569f957c.mp h_pre_0)) ((h_atom_f3e1b3d3ff276cb1.mp h_pre_1)) ((h_atom_0c35b900390568d1.mp h_pre_2))).2)))

theorem stage8_map_aba331383e68dc4e
    (c : CanonLaw.Stage7.ConsentProcedureIntegration.ConsentProcedureCase)
    (atom_7d5f77b4569f957c : Prop)
    (h_atom_7d5f77b4569f957c : atom_7d5f77b4569f957c ↔ (CanonLaw.Stage7.ConsentProcedureIntegration.ConsentProcedureCase.actRequiresConsent c = true))
    (atom_2910214cd023e462 : Prop)
    (h_atom_2910214cd023e462 : atom_2910214cd023e462 ↔ (CanonLaw.Stage7.ConsentProcedureIntegration.ConsentObtainedByCanon127 c = true))
    (atom_ba382ce210f8cfda : Prop)
    (h_atom_ba382ce210f8cfda : atom_ba382ce210f8cfda ↔ (CanonLaw.Stage7.ConsentProcedureIntegration.ConsentConditionByCanon627 c = true))
    : ((atom_7d5f77b4569f957c) → ((atom_2910214cd023e462) → (atom_ba382ce210f8cfda))) := by
  intro h_pre_0 h_pre_1
  exact (h_atom_ba382ce210f8cfda.mpr (@CanonLaw.Stage7.ConsentProcedureIntegration.canon127_group_consent_supplies_canon627_condition c ((h_atom_7d5f77b4569f957c.mp h_pre_0)) ((h_atom_2910214cd023e462.mp h_pre_1))))

theorem stage8_map_163f4dbd9471d0cf
    (atom_3c70a48723a8586b : Prop)
    (h_atom_3c70a48723a8586b : atom_3c70a48723a8586b ↔ (CanonLaw.Stage7.ConsentProcedureIntegration.ConsentObtainedByCanon127
    (CanonLaw.Stage7.ConsentProcedureIntegration.ConsentProcedureCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "institute-superior-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "institute-1") (CanonLaw.Ontology.EventId.mk "consent-act-1") true true
      true) =
  true))
    (atom_aefe51e5d4483961 : Prop)
    (h_atom_aefe51e5d4483961 : atom_aefe51e5d4483961 ↔ (CanonLaw.Stage7.ConsentProcedureIntegration.ConsentConditionByCanon627
    (CanonLaw.Stage7.ConsentProcedureIntegration.ConsentProcedureCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "institute-superior-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "institute-1") (CanonLaw.Ontology.EventId.mk "consent-act-1") true true
      true) =
  true))
    : ((atom_3c70a48723a8586b) ∧ (atom_aefe51e5d4483961)) := by
  exact (And.intro ((h_atom_3c70a48723a8586b.mpr (@CanonLaw.Stage7.ConsentProcedureIntegration.group_consent_positive_case).1)) ((h_atom_aefe51e5d4483961.mpr (@CanonLaw.Stage7.ConsentProcedureIntegration.group_consent_positive_case).2)))

theorem stage8_map_2e3c888d3f382310
    (c : CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase)
    (atom_48e7b8feb5c3397e : Prop)
    (h_atom_48e7b8feb5c3397e : atom_48e7b8feb5c3397e ↔ (CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase.subjectUnderChurchGovernance c = true))
    (atom_b74bf45969afd163 : Prop)
    (h_atom_b74bf45969afd163 : atom_b74bf45969afd163 ↔ (CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase.noDivineLawConflict c = true))
    (atom_c0d2700ce0bdd394 : Prop)
    (h_atom_c0d2700ce0bdd394 : atom_c0d2700ce0bdd394 ↔ (CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase.noCanonLawException c = false))
    (atom_f12c7213708ddd84 : Prop)
    (h_atom_f12c7213708ddd84 : atom_f12c7213708ddd84 ↔ (CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase.judgeDirectsWitnessEvidence c = true))
    (atom_cc76bb86b570d9bc : Prop)
    (h_atom_cc76bb86b570d9bc : atom_cc76bb86b570d9bc ↔ (CanonLaw.Stage7.ContractEvidenceIntegration.CivilContractNormsReceivedByCanon1290 c = false))
    (atom_0f47a39cf0913ac5 : Prop)
    (h_atom_0f47a39cf0913ac5 : atom_0f47a39cf0913ac5 ↔ (CanonLaw.Stage7.ContractEvidenceIntegration.WitnessEvidenceRouteByCanon1547 c = true))
    : ((atom_48e7b8feb5c3397e) → ((atom_b74bf45969afd163) → ((atom_c0d2700ce0bdd394) → ((atom_f12c7213708ddd84) → ((atom_cc76bb86b570d9bc) ∧ (atom_0f47a39cf0913ac5)))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_cc76bb86b570d9bc.mpr (@CanonLaw.Stage7.ContractEvidenceIntegration.canon1290_exception_and_canon1547_evidence_route_are_distinct c ((h_atom_48e7b8feb5c3397e.mp h_pre_0)) ((h_atom_b74bf45969afd163.mp h_pre_1)) ((h_atom_c0d2700ce0bdd394.mp h_pre_2)) ((h_atom_f12c7213708ddd84.mp h_pre_3))).1)) ((h_atom_0f47a39cf0913ac5.mpr (@CanonLaw.Stage7.ContractEvidenceIntegration.canon1290_exception_and_canon1547_evidence_route_are_distinct c ((h_atom_48e7b8feb5c3397e.mp h_pre_0)) ((h_atom_b74bf45969afd163.mp h_pre_1)) ((h_atom_c0d2700ce0bdd394.mp h_pre_2)) ((h_atom_f12c7213708ddd84.mp h_pre_3))).2)))

theorem stage8_map_5a8b98624206cd2f
    (c : CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase)
    (atom_48e7b8feb5c3397e : Prop)
    (h_atom_48e7b8feb5c3397e : atom_48e7b8feb5c3397e ↔ (CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase.subjectUnderChurchGovernance c = true))
    (atom_b74bf45969afd163 : Prop)
    (h_atom_b74bf45969afd163 : atom_b74bf45969afd163 ↔ (CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase.noDivineLawConflict c = true))
    (atom_97e7e0a4763aea30 : Prop)
    (h_atom_97e7e0a4763aea30 : atom_97e7e0a4763aea30 ↔ (CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase.noCanonLawException c = true))
    (atom_65676e246aee5079 : Prop)
    (h_atom_65676e246aee5079 : atom_65676e246aee5079 ↔ (CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase.judgeDirectsWitnessEvidence c = false))
    (atom_20a1e92f40848b53 : Prop)
    (h_atom_20a1e92f40848b53 : atom_20a1e92f40848b53 ↔ (CanonLaw.Stage7.ContractEvidenceIntegration.CivilContractNormsReceivedByCanon1290 c = true))
    (atom_e0c65d5c60f00e79 : Prop)
    (h_atom_e0c65d5c60f00e79 : atom_e0c65d5c60f00e79 ↔ (CanonLaw.Stage7.ContractEvidenceIntegration.WitnessEvidenceRouteByCanon1547 c = false))
    : ((atom_48e7b8feb5c3397e) → ((atom_b74bf45969afd163) → ((atom_97e7e0a4763aea30) → ((atom_65676e246aee5079) → ((atom_20a1e92f40848b53) ∧ (atom_e0c65d5c60f00e79)))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_20a1e92f40848b53.mpr (@CanonLaw.Stage7.ContractEvidenceIntegration.received_contract_norms_do_not_supply_evidence_direction c ((h_atom_48e7b8feb5c3397e.mp h_pre_0)) ((h_atom_b74bf45969afd163.mp h_pre_1)) ((h_atom_97e7e0a4763aea30.mp h_pre_2)) ((h_atom_65676e246aee5079.mp h_pre_3))).1)) ((h_atom_e0c65d5c60f00e79.mpr (@CanonLaw.Stage7.ContractEvidenceIntegration.received_contract_norms_do_not_supply_evidence_direction c ((h_atom_48e7b8feb5c3397e.mp h_pre_0)) ((h_atom_b74bf45969afd163.mp h_pre_1)) ((h_atom_97e7e0a4763aea30.mp h_pre_2)) ((h_atom_65676e246aee5079.mp h_pre_3))).2)))

theorem stage8_map_887e18312d95a299
    (c : CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase)
    (atom_854823feb32b3f61 : Prop)
    (h_atom_854823feb32b3f61 : atom_854823feb32b3f61 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1651Decree c =
  CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1363ExecutionDecree c))
    (atom_d2662eb6e9edad9a : Prop)
    (h_atom_d2662eb6e9edad9a : atom_d2662eb6e9edad9a ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1651Judgment c =
  CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1363ResJudicataJudgment c))
    (atom_2b8f66bd95a9bd9e : Prop)
    (h_atom_2b8f66bd95a9bd9e : atom_2b8f66bd95a9bd9e ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.issued c = true))
    (atom_f71f7d8e6e2a13f9 : Prop)
    (h_atom_f71f7d8e6e2a13f9 : atom_f71f7d8e6e2a13f9 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.applicablePeriodExpiredSinceResJudicata c = false))
    (atom_ec464d191a5fc721 : Prop)
    (h_atom_ec464d191a5fc721 : atom_ec464d191a5fc721 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionPrescriptionByCanon1363 c = false))
    (atom_4b9f3766965f61fd : Prop)
    (h_atom_4b9f3766965f61fd : atom_4b9f3766965f61fd ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionRouteByCanons1363And1651 c = true))
    : ((atom_854823feb32b3f61) → ((atom_d2662eb6e9edad9a) → ((atom_2b8f66bd95a9bd9e) → ((atom_f71f7d8e6e2a13f9) → ((atom_854823feb32b3f61) ∧ ((atom_d2662eb6e9edad9a) ∧ ((atom_ec464d191a5fc721) ∧ (atom_4b9f3766965f61fd)))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_854823feb32b3f61.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.current_period_preserves_modeled_execution_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_f71f7d8e6e2a13f9.mp h_pre_3))).1)) ((And.intro ((h_atom_d2662eb6e9edad9a.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.current_period_preserves_modeled_execution_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_f71f7d8e6e2a13f9.mp h_pre_3))).2.1)) ((And.intro ((h_atom_ec464d191a5fc721.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.current_period_preserves_modeled_execution_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_f71f7d8e6e2a13f9.mp h_pre_3))).2.2.1)) ((h_atom_4b9f3766965f61fd.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.current_period_preserves_modeled_execution_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_f71f7d8e6e2a13f9.mp h_pre_3))).2.2.2)))))))

theorem stage8_map_3e78e5be95a01a80
    (atom_0fec31a9c013c001 : Prop)
    (h_atom_0fec31a9c013c001 : atom_0fec31a9c013c001 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1651Decree
    (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.mk
      (CanonLaw.Ontology.EventId.mk "executory-decree-1") (CanonLaw.Ontology.EventId.mk "executory-decree-1")
      (CanonLaw.Ontology.EventId.mk "final-judgment-1") (CanonLaw.Ontology.EventId.mk "final-judgment-1") true true
      false false true) =
  CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1363ExecutionDecree
    (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.mk
      (CanonLaw.Ontology.EventId.mk "executory-decree-1") (CanonLaw.Ontology.EventId.mk "executory-decree-1")
      (CanonLaw.Ontology.EventId.mk "final-judgment-1") (CanonLaw.Ontology.EventId.mk "final-judgment-1") true true
      false false true)))
    (atom_b8bdc2d724826fb7 : Prop)
    (h_atom_b8bdc2d724826fb7 : atom_b8bdc2d724826fb7 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1651Judgment
    (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.mk
      (CanonLaw.Ontology.EventId.mk "executory-decree-1") (CanonLaw.Ontology.EventId.mk "executory-decree-1")
      (CanonLaw.Ontology.EventId.mk "final-judgment-1") (CanonLaw.Ontology.EventId.mk "final-judgment-1") true true
      false false true) =
  CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1363ResJudicataJudgment
    (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.mk
      (CanonLaw.Ontology.EventId.mk "executory-decree-1") (CanonLaw.Ontology.EventId.mk "executory-decree-1")
      (CanonLaw.Ontology.EventId.mk "final-judgment-1") (CanonLaw.Ontology.EventId.mk "final-judgment-1") true true
      false false true)))
    (atom_f0cace6f6850ec06 : Prop)
    (h_atom_f0cace6f6850ec06 : atom_f0cace6f6850ec06 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutoryDecreeGateByCanon1651
    (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.mk
      (CanonLaw.Ontology.EventId.mk "executory-decree-1") (CanonLaw.Ontology.EventId.mk "executory-decree-1")
      (CanonLaw.Ontology.EventId.mk "final-judgment-1") (CanonLaw.Ontology.EventId.mk "final-judgment-1") true true
      false false true) =
  true))
    (atom_4bdab66adb352eb8 : Prop)
    (h_atom_4bdab66adb352eb8 : atom_4bdab66adb352eb8 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionPrescriptionByCanon1363
    (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.mk
      (CanonLaw.Ontology.EventId.mk "executory-decree-1") (CanonLaw.Ontology.EventId.mk "executory-decree-1")
      (CanonLaw.Ontology.EventId.mk "final-judgment-1") (CanonLaw.Ontology.EventId.mk "final-judgment-1") true true
      false false true) =
  true))
    (atom_63efcb6b49e74424 : Prop)
    (h_atom_63efcb6b49e74424 : atom_63efcb6b49e74424 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionRouteByCanons1363And1651
    (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.mk
      (CanonLaw.Ontology.EventId.mk "executory-decree-1") (CanonLaw.Ontology.EventId.mk "executory-decree-1")
      (CanonLaw.Ontology.EventId.mk "final-judgment-1") (CanonLaw.Ontology.EventId.mk "final-judgment-1") true true
      false false true) =
  false))
    : ((atom_0fec31a9c013c001) ∧ ((atom_b8bdc2d724826fb7) ∧ ((atom_f0cace6f6850ec06) ∧ ((atom_4bdab66adb352eb8) ∧ (atom_63efcb6b49e74424))))) := by
  exact (And.intro ((h_atom_0fec31a9c013c001.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.expired_execution_counterexample).1)) ((And.intro ((h_atom_b8bdc2d724826fb7.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.expired_execution_counterexample).2.1)) ((And.intro ((h_atom_f0cace6f6850ec06.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.expired_execution_counterexample).2.2.1)) ((And.intro ((h_atom_4bdab66adb352eb8.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.expired_execution_counterexample).2.2.2.1)) ((h_atom_63efcb6b49e74424.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.expired_execution_counterexample).2.2.2.2)))))))))

theorem stage8_map_2bcb09356c242344
    (c : CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase)
    (atom_854823feb32b3f61 : Prop)
    (h_atom_854823feb32b3f61 : atom_854823feb32b3f61 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1651Decree c =
  CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1363ExecutionDecree c))
    (atom_d2662eb6e9edad9a : Prop)
    (h_atom_d2662eb6e9edad9a : atom_d2662eb6e9edad9a ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1651Judgment c =
  CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1363ResJudicataJudgment c))
    (atom_2b8f66bd95a9bd9e : Prop)
    (h_atom_2b8f66bd95a9bd9e : atom_2b8f66bd95a9bd9e ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.issued c = true))
    (atom_a25a7c381283916c : Prop)
    (h_atom_a25a7c381283916c : atom_a25a7c381283916c ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.penaltyImposedOrDeclaredExtraJudicially c = true))
    (atom_75c355c329e93478 : Prop)
    (h_atom_75c355c329e93478 : atom_75c355c329e93478 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.executionDecreeNotified c = false))
    (atom_87a8ba9e16e2b41e : Prop)
    (h_atom_87a8ba9e16e2b41e : atom_87a8ba9e16e2b41e ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.applicablePeriodExpiredSinceResJudicata c = true))
    (atom_93f13912ac34b01c : Prop)
    (h_atom_93f13912ac34b01c : atom_93f13912ac34b01c ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutoryDecreeGateByCanon1651 c = true))
    (atom_6e71b3551628660d : Prop)
    (h_atom_6e71b3551628660d : atom_6e71b3551628660d ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionPrescriptionByCanon1363 c = true))
    (atom_83ceea3b8ce95e9a : Prop)
    (h_atom_83ceea3b8ce95e9a : atom_83ceea3b8ce95e9a ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionRouteByCanons1363And1651 c = false))
    : ((atom_854823feb32b3f61) → ((atom_d2662eb6e9edad9a) → ((atom_2b8f66bd95a9bd9e) → ((atom_a25a7c381283916c) → ((atom_75c355c329e93478) → ((atom_87a8ba9e16e2b41e) → ((atom_854823feb32b3f61) ∧ ((atom_d2662eb6e9edad9a) ∧ ((atom_93f13912ac34b01c) ∧ ((atom_6e71b3551628660d) ∧ (atom_83ceea3b8ce95e9a))))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5
  exact (And.intro ((h_atom_854823feb32b3f61.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.extra_judicial_execution_expiry_blocks_modeled_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_a25a7c381283916c.mp h_pre_3)) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).1)) ((And.intro ((h_atom_d2662eb6e9edad9a.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.extra_judicial_execution_expiry_blocks_modeled_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_a25a7c381283916c.mp h_pre_3)) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).2.1)) ((And.intro ((h_atom_93f13912ac34b01c.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.extra_judicial_execution_expiry_blocks_modeled_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_a25a7c381283916c.mp h_pre_3)) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).2.2.1)) ((And.intro ((h_atom_6e71b3551628660d.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.extra_judicial_execution_expiry_blocks_modeled_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_a25a7c381283916c.mp h_pre_3)) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).2.2.2.1)) ((h_atom_83ceea3b8ce95e9a.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.extra_judicial_execution_expiry_blocks_modeled_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_a25a7c381283916c.mp h_pre_3)) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).2.2.2.2)))))))))

theorem stage8_map_a55aeb26d3dff0d6
    (c : CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase)
    (atom_854823feb32b3f61 : Prop)
    (h_atom_854823feb32b3f61 : atom_854823feb32b3f61 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1651Decree c =
  CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1363ExecutionDecree c))
    (atom_d2662eb6e9edad9a : Prop)
    (h_atom_d2662eb6e9edad9a : atom_d2662eb6e9edad9a ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1651Judgment c =
  CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1363ResJudicataJudgment c))
    (atom_2b8f66bd95a9bd9e : Prop)
    (h_atom_2b8f66bd95a9bd9e : atom_2b8f66bd95a9bd9e ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.issued c = true))
    (atom_7e02a2eb7b6e1c67 : Prop)
    (h_atom_7e02a2eb7b6e1c67 : atom_7e02a2eb7b6e1c67 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.sentenceOrDecreeIsFinal c = true))
    (atom_75c355c329e93478 : Prop)
    (h_atom_75c355c329e93478 : atom_75c355c329e93478 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.executionDecreeNotified c = false))
    (atom_87a8ba9e16e2b41e : Prop)
    (h_atom_87a8ba9e16e2b41e : atom_87a8ba9e16e2b41e ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.applicablePeriodExpiredSinceResJudicata c = true))
    (atom_93f13912ac34b01c : Prop)
    (h_atom_93f13912ac34b01c : atom_93f13912ac34b01c ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutoryDecreeGateByCanon1651 c = true))
    (atom_6e71b3551628660d : Prop)
    (h_atom_6e71b3551628660d : atom_6e71b3551628660d ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionPrescriptionByCanon1363 c = true))
    (atom_83ceea3b8ce95e9a : Prop)
    (h_atom_83ceea3b8ce95e9a : atom_83ceea3b8ce95e9a ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionRouteByCanons1363And1651 c = false))
    : ((atom_854823feb32b3f61) → ((atom_d2662eb6e9edad9a) → ((atom_2b8f66bd95a9bd9e) → ((atom_7e02a2eb7b6e1c67) → ((atom_75c355c329e93478) → ((atom_87a8ba9e16e2b41e) → ((atom_854823feb32b3f61) ∧ ((atom_d2662eb6e9edad9a) ∧ ((atom_93f13912ac34b01c) ∧ ((atom_6e71b3551628660d) ∧ (atom_83ceea3b8ce95e9a))))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5
  exact (And.intro ((h_atom_854823feb32b3f61.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.final_sentence_execution_expiry_blocks_modeled_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_7e02a2eb7b6e1c67.mp h_pre_3)) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).1)) ((And.intro ((h_atom_d2662eb6e9edad9a.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.final_sentence_execution_expiry_blocks_modeled_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_7e02a2eb7b6e1c67.mp h_pre_3)) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).2.1)) ((And.intro ((h_atom_93f13912ac34b01c.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.final_sentence_execution_expiry_blocks_modeled_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_7e02a2eb7b6e1c67.mp h_pre_3)) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).2.2.1)) ((And.intro ((h_atom_6e71b3551628660d.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.final_sentence_execution_expiry_blocks_modeled_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_7e02a2eb7b6e1c67.mp h_pre_3)) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).2.2.2.1)) ((h_atom_83ceea3b8ce95e9a.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.final_sentence_execution_expiry_blocks_modeled_route c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((h_atom_7e02a2eb7b6e1c67.mp h_pre_3)) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).2.2.2.2)))))))))

theorem stage8_map_8db868d499e9a745
    (c : CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase)
    (atom_854823feb32b3f61 : Prop)
    (h_atom_854823feb32b3f61 : atom_854823feb32b3f61 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1651Decree c =
  CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1363ExecutionDecree c))
    (atom_d2662eb6e9edad9a : Prop)
    (h_atom_d2662eb6e9edad9a : atom_d2662eb6e9edad9a ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1651Judgment c =
  CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.canon1363ResJudicataJudgment c))
    (atom_2b8f66bd95a9bd9e : Prop)
    (h_atom_2b8f66bd95a9bd9e : atom_2b8f66bd95a9bd9e ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.issued c = true))
    (atom_7e02a2eb7b6e1c67 : Prop)
    (h_atom_7e02a2eb7b6e1c67 : atom_7e02a2eb7b6e1c67 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.sentenceOrDecreeIsFinal c = true))
    (atom_a25a7c381283916c : Prop)
    (h_atom_a25a7c381283916c : atom_a25a7c381283916c ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.penaltyImposedOrDeclaredExtraJudicially c = true))
    (atom_75c355c329e93478 : Prop)
    (h_atom_75c355c329e93478 : atom_75c355c329e93478 ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.executionDecreeNotified c = false))
    (atom_87a8ba9e16e2b41e : Prop)
    (h_atom_87a8ba9e16e2b41e : atom_87a8ba9e16e2b41e ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase.applicablePeriodExpiredSinceResJudicata c = true))
    (atom_93f13912ac34b01c : Prop)
    (h_atom_93f13912ac34b01c : atom_93f13912ac34b01c ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutoryDecreeGateByCanon1651 c = true))
    (atom_6e71b3551628660d : Prop)
    (h_atom_6e71b3551628660d : atom_6e71b3551628660d ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionPrescriptionByCanon1363 c = true))
    (atom_83ceea3b8ce95e9a : Prop)
    (h_atom_83ceea3b8ce95e9a : atom_83ceea3b8ce95e9a ↔ (CanonLaw.Stage7.ExecutionPrescriptionIntegration.ExecutionRouteByCanons1363And1651 c = false))
    : ((atom_854823feb32b3f61) → ((atom_d2662eb6e9edad9a) → ((atom_2b8f66bd95a9bd9e) → (((atom_7e02a2eb7b6e1c67) ∨ (atom_a25a7c381283916c)) → ((atom_75c355c329e93478) → ((atom_87a8ba9e16e2b41e) → ((atom_854823feb32b3f61) ∧ ((atom_d2662eb6e9edad9a) ∧ ((atom_93f13912ac34b01c) ∧ ((atom_6e71b3551628660d) ∧ (atom_83ceea3b8ce95e9a))))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5
  exact (And.intro ((h_atom_854823feb32b3f61.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.issued_decree_does_not_defeat_execution_prescription c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((Or.elim h_pre_3 (fun stage8_h_1 => Or.inl (h_atom_7e02a2eb7b6e1c67.mp stage8_h_1)) (fun stage8_h_2 => Or.inr (h_atom_a25a7c381283916c.mp stage8_h_2)))) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).1)) ((And.intro ((h_atom_d2662eb6e9edad9a.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.issued_decree_does_not_defeat_execution_prescription c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((Or.elim h_pre_3 (fun stage8_h_1 => Or.inl (h_atom_7e02a2eb7b6e1c67.mp stage8_h_1)) (fun stage8_h_2 => Or.inr (h_atom_a25a7c381283916c.mp stage8_h_2)))) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).2.1)) ((And.intro ((h_atom_93f13912ac34b01c.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.issued_decree_does_not_defeat_execution_prescription c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((Or.elim h_pre_3 (fun stage8_h_1 => Or.inl (h_atom_7e02a2eb7b6e1c67.mp stage8_h_1)) (fun stage8_h_2 => Or.inr (h_atom_a25a7c381283916c.mp stage8_h_2)))) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).2.2.1)) ((And.intro ((h_atom_6e71b3551628660d.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.issued_decree_does_not_defeat_execution_prescription c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((Or.elim h_pre_3 (fun stage8_h_1 => Or.inl (h_atom_7e02a2eb7b6e1c67.mp stage8_h_1)) (fun stage8_h_2 => Or.inr (h_atom_a25a7c381283916c.mp stage8_h_2)))) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).2.2.2.1)) ((h_atom_83ceea3b8ce95e9a.mpr (@CanonLaw.Stage7.ExecutionPrescriptionIntegration.issued_decree_does_not_defeat_execution_prescription c ((h_atom_854823feb32b3f61.mp h_pre_0)) ((h_atom_d2662eb6e9edad9a.mp h_pre_1)) ((h_atom_2b8f66bd95a9bd9e.mp h_pre_2)) ((Or.elim h_pre_3 (fun stage8_h_1 => Or.inl (h_atom_7e02a2eb7b6e1c67.mp stage8_h_1)) (fun stage8_h_2 => Or.inr (h_atom_a25a7c381283916c.mp stage8_h_2)))) ((h_atom_75c355c329e93478.mp h_pre_4)) ((h_atom_87a8ba9e16e2b41e.mp h_pre_5))).2.2.2.2)))))))))

theorem stage8_map_2e280330800f09fe
    (c : CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase)
    (atom_b1f946f96de560dd : Prop)
    (h_atom_b1f946f96de560dd : atom_b1f946f96de560dd ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.bishopIsDiocesan c = true))
    (atom_30a0625ef85e4fa7 : Prop)
    (h_atom_30a0625ef85e4fa7 : atom_30a0625ef85e4fa7 ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.consultorsHeard c = true))
    (atom_0ad270e06094e7a7 : Prop)
    (h_atom_0ad270e06094e7a7 : atom_0ad270e06094e7a7 ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.financeCouncilHeard c = true))
    (atom_7176cf2c4181d962 : Prop)
    (h_atom_7176cf2c4181d962 : atom_7176cf2c4181d962 ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.officerFinancialExpert c = true))
    (atom_824cef036b1b385d : Prop)
    (h_atom_824cef036b1b385d : atom_824cef036b1b385d ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.officerHonest c = true))
    (atom_9a61be244cfd1f39 : Prop)
    (h_atom_9a61be244cfd1f39 : atom_9a61be244cfd1f39 ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.specifiedDelegatedFunction c = true))
    (atom_0b6d2418bb5a913a : Prop)
    (h_atom_0b6d2418bb5a913a : atom_0b6d2418bb5a913a ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.yearEnd c = true))
    (atom_5590f0c21517280f : Prop)
    (h_atom_5590f0c21517280f : atom_5590f0c21517280f ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.AppointmentGateByCanon494 c = true))
    (atom_970fda0f5d2c5182 : Prop)
    (h_atom_970fda0f5d2c5182 : atom_970fda0f5d2c5182 ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.DelegatedFunctionByCanon1278 c = true))
    (atom_b5e65c7a947be2c9 : Prop)
    (h_atom_b5e65c7a947be2c9 : atom_b5e65c7a947be2c9 ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.AnnualAccountDutyByCanon494 c = true))
    : ((atom_b1f946f96de560dd) → ((atom_30a0625ef85e4fa7) → ((atom_0ad270e06094e7a7) → ((atom_7176cf2c4181d962) → ((atom_824cef036b1b385d) → ((atom_9a61be244cfd1f39) → ((atom_0b6d2418bb5a913a) → ((atom_5590f0c21517280f) ∧ ((atom_970fda0f5d2c5182) ∧ (atom_b5e65c7a947be2c9)))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5 h_pre_6
  exact (And.intro ((h_atom_5590f0c21517280f.mpr (@CanonLaw.Stage7.FinanceOfficerIntegration.appointed_officer_delegation_and_accounting_route c ((h_atom_b1f946f96de560dd.mp h_pre_0)) ((h_atom_30a0625ef85e4fa7.mp h_pre_1)) ((h_atom_0ad270e06094e7a7.mp h_pre_2)) ((h_atom_7176cf2c4181d962.mp h_pre_3)) ((h_atom_824cef036b1b385d.mp h_pre_4)) ((h_atom_9a61be244cfd1f39.mp h_pre_5)) ((h_atom_0b6d2418bb5a913a.mp h_pre_6))).1)) ((And.intro ((h_atom_970fda0f5d2c5182.mpr (@CanonLaw.Stage7.FinanceOfficerIntegration.appointed_officer_delegation_and_accounting_route c ((h_atom_b1f946f96de560dd.mp h_pre_0)) ((h_atom_30a0625ef85e4fa7.mp h_pre_1)) ((h_atom_0ad270e06094e7a7.mp h_pre_2)) ((h_atom_7176cf2c4181d962.mp h_pre_3)) ((h_atom_824cef036b1b385d.mp h_pre_4)) ((h_atom_9a61be244cfd1f39.mp h_pre_5)) ((h_atom_0b6d2418bb5a913a.mp h_pre_6))).2.1)) ((h_atom_b5e65c7a947be2c9.mpr (@CanonLaw.Stage7.FinanceOfficerIntegration.appointed_officer_delegation_and_accounting_route c ((h_atom_b1f946f96de560dd.mp h_pre_0)) ((h_atom_30a0625ef85e4fa7.mp h_pre_1)) ((h_atom_0ad270e06094e7a7.mp h_pre_2)) ((h_atom_7176cf2c4181d962.mp h_pre_3)) ((h_atom_824cef036b1b385d.mp h_pre_4)) ((h_atom_9a61be244cfd1f39.mp h_pre_5)) ((h_atom_0b6d2418bb5a913a.mp h_pre_6))).2.2)))))

theorem stage8_map_5763ac36a4254de5
    (c : CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase)
    (atom_b1f946f96de560dd : Prop)
    (h_atom_b1f946f96de560dd : atom_b1f946f96de560dd ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.bishopIsDiocesan c = true))
    (atom_9a61be244cfd1f39 : Prop)
    (h_atom_9a61be244cfd1f39 : atom_9a61be244cfd1f39 ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.specifiedDelegatedFunction c = true))
    (atom_195ec7689d5eb95f : Prop)
    (h_atom_195ec7689d5eb95f : atom_195ec7689d5eb95f ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.withinBudget c = true))
    (atom_cad3388ca154ff9a : Prop)
    (h_atom_cad3388ca154ff9a : atom_cad3388ca154ff9a ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.authorizedExpense c = false))
    (atom_970fda0f5d2c5182 : Prop)
    (h_atom_970fda0f5d2c5182 : atom_970fda0f5d2c5182 ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.DelegatedFunctionByCanon1278 c = true))
    (atom_730cfc5333b9c365 : Prop)
    (h_atom_730cfc5333b9c365 : atom_730cfc5333b9c365 ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.ExpenseAuthorityByCanon494 c = false))
    : ((atom_b1f946f96de560dd) → ((atom_9a61be244cfd1f39) → ((atom_195ec7689d5eb95f) → ((atom_cad3388ca154ff9a) → ((atom_970fda0f5d2c5182) ∧ (atom_730cfc5333b9c365)))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_970fda0f5d2c5182.mpr (@CanonLaw.Stage7.FinanceOfficerIntegration.delegated_function_without_expense_authorization_is_blocked c ((h_atom_b1f946f96de560dd.mp h_pre_0)) ((h_atom_9a61be244cfd1f39.mp h_pre_1)) ((h_atom_195ec7689d5eb95f.mp h_pre_2)) ((h_atom_cad3388ca154ff9a.mp h_pre_3))).1)) ((h_atom_730cfc5333b9c365.mpr (@CanonLaw.Stage7.FinanceOfficerIntegration.delegated_function_without_expense_authorization_is_blocked c ((h_atom_b1f946f96de560dd.mp h_pre_0)) ((h_atom_9a61be244cfd1f39.mp h_pre_1)) ((h_atom_195ec7689d5eb95f.mp h_pre_2)) ((h_atom_cad3388ca154ff9a.mp h_pre_3))).2)))

theorem stage8_map_72ba6ea9a99900af
    (atom_7f90b6fdf1b51643 : Prop)
    (h_atom_7f90b6fdf1b51643 : atom_7f90b6fdf1b51643 ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.AppointmentGateByCanon494
    (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "diocesan-bishop-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "finance-officer-1") (CanonLaw.Ontology.JurisdictionId.mk "diocese-2")
      (CanonLaw.Ontology.EventId.mk "fiscal-year-1") true true true true true true true true true) =
  true))
    (atom_1ff3cf4cfeb0dc78 : Prop)
    (h_atom_1ff3cf4cfeb0dc78 : atom_1ff3cf4cfeb0dc78 ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.DelegatedFunctionByCanon1278
    (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "diocesan-bishop-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "finance-officer-1") (CanonLaw.Ontology.JurisdictionId.mk "diocese-2")
      (CanonLaw.Ontology.EventId.mk "fiscal-year-1") true true true true true true true true true) =
  true))
    (atom_278bb1bfb5de0539 : Prop)
    (h_atom_278bb1bfb5de0539 : atom_278bb1bfb5de0539 ↔ (CanonLaw.Stage7.FinanceOfficerIntegration.AnnualAccountDutyByCanon494
    (CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "diocesan-bishop-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "finance-officer-1") (CanonLaw.Ontology.JurisdictionId.mk "diocese-2")
      (CanonLaw.Ontology.EventId.mk "fiscal-year-1") true true true true true true true true true) =
  true))
    : ((atom_7f90b6fdf1b51643) ∧ ((atom_1ff3cf4cfeb0dc78) ∧ (atom_278bb1bfb5de0539))) := by
  exact (And.intro ((h_atom_7f90b6fdf1b51643.mpr (@CanonLaw.Stage7.FinanceOfficerIntegration.finance_officer_positive_case).1)) ((And.intro ((h_atom_1ff3cf4cfeb0dc78.mpr (@CanonLaw.Stage7.FinanceOfficerIntegration.finance_officer_positive_case).2.1)) ((h_atom_278bb1bfb5de0539.mpr (@CanonLaw.Stage7.FinanceOfficerIntegration.finance_officer_positive_case).2.2)))))

theorem stage8_map_0cf014bdce671556
    (atom_47a41ec2862f0671 : Prop)
    (h_atom_47a41ec2862f0671 : atom_47a41ec2862f0671 ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.EcclesialPurposeByCanon114
    (CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "foundation-1") (CanonLaw.Ontology.EventId.mk "foundation-erection-1") true
      true true true false false true) =
  true))
    (atom_8cdaa8b0bfe96346 : Prop)
    (h_atom_8cdaa8b0bfe96346 : atom_8cdaa8b0bfe96346 ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.AutonomousFoundationClassByCanon1303
    (CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "foundation-1") (CanonLaw.Ontology.EventId.mk "foundation-erection-1") true
      true true true false false true) =
  true))
    : ((atom_47a41ec2862f0671) ∧ (atom_8cdaa8b0bfe96346)) := by
  exact (And.intro ((h_atom_47a41ec2862f0671.mpr (@CanonLaw.Stage7.FoundationPurposeIntegration.autonomous_foundation_positive_case).1)) ((h_atom_8cdaa8b0bfe96346.mpr (@CanonLaw.Stage7.FoundationPurposeIntegration.autonomous_foundation_positive_case).2)))

theorem stage8_map_3fd1a7bdd13bc24f
    (c : CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase)
    (atom_74a76998fa6ff0f7 : Prop)
    (h_atom_74a76998fa6ff0f7 : atom_74a76998fa6ff0f7 ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase.aggregateOfThings c = true))
    (atom_d38f49d31f58ddbb : Prop)
    (h_atom_d38f49d31f58ddbb : atom_d38f49d31f58ddbb ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase.ecclesialMission c = true))
    (atom_41d295195bd2601c : Prop)
    (h_atom_41d295195bd2601c : atom_41d295195bd2601c ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase.transcendsIndividuals c = true))
    (atom_c03d1ff19ddb9ca7 : Prop)
    (h_atom_c03d1ff19ddb9ca7 : atom_c03d1ff19ddb9ca7 ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase.piety c = true))
    (atom_4769e6c79f70764b : Prop)
    (h_atom_4769e6c79f70764b : atom_4769e6c79f70764b ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase.competentErectionAsJuridicPerson c = true))
    (atom_b159c7c91d22b949 : Prop)
    (h_atom_b159c7c91d22b949 : atom_b159c7c91d22b949 ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.EcclesialPurposeByCanon114 c = true))
    (atom_e6102350da6b7f00 : Prop)
    (h_atom_e6102350da6b7f00 : atom_e6102350da6b7f00 ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.AutonomousFoundationClassByCanon1303 c = true))
    : ((atom_74a76998fa6ff0f7) → ((atom_d38f49d31f58ddbb) → ((atom_41d295195bd2601c) → ((atom_c03d1ff19ddb9ca7) → ((atom_4769e6c79f70764b) → ((atom_b159c7c91d22b949) ∧ (atom_e6102350da6b7f00))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4
  exact (And.intro ((h_atom_b159c7c91d22b949.mpr (@CanonLaw.Stage7.FoundationPurposeIntegration.canon114_purpose_derives_canon1303_purpose_input c ((h_atom_74a76998fa6ff0f7.mp h_pre_0)) ((h_atom_d38f49d31f58ddbb.mp h_pre_1)) ((h_atom_41d295195bd2601c.mp h_pre_2)) ((h_atom_c03d1ff19ddb9ca7.mp h_pre_3)) ((h_atom_4769e6c79f70764b.mp h_pre_4))).1)) ((h_atom_e6102350da6b7f00.mpr (@CanonLaw.Stage7.FoundationPurposeIntegration.canon114_purpose_derives_canon1303_purpose_input c ((h_atom_74a76998fa6ff0f7.mp h_pre_0)) ((h_atom_d38f49d31f58ddbb.mp h_pre_1)) ((h_atom_41d295195bd2601c.mp h_pre_2)) ((h_atom_c03d1ff19ddb9ca7.mp h_pre_3)) ((h_atom_4769e6c79f70764b.mp h_pre_4))).2)))

theorem stage8_map_294204d409c04231
    (c : CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase)
    (atom_74a76998fa6ff0f7 : Prop)
    (h_atom_74a76998fa6ff0f7 : atom_74a76998fa6ff0f7 ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase.aggregateOfThings c = true))
    (atom_d38f49d31f58ddbb : Prop)
    (h_atom_d38f49d31f58ddbb : atom_d38f49d31f58ddbb ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase.ecclesialMission c = true))
    (atom_1efe8d067d56502c : Prop)
    (h_atom_1efe8d067d56502c : atom_1efe8d067d56502c ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase.transcendsIndividuals c = false))
    (atom_4769e6c79f70764b : Prop)
    (h_atom_4769e6c79f70764b : atom_4769e6c79f70764b ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase.competentErectionAsJuridicPerson c = true))
    (atom_eef96949643a6ae6 : Prop)
    (h_atom_eef96949643a6ae6 : atom_eef96949643a6ae6 ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.EcclesialPurposeByCanon114 c = false))
    (atom_62caed9640ba70ed : Prop)
    (h_atom_62caed9640ba70ed : atom_62caed9640ba70ed ↔ (CanonLaw.Stage7.FoundationPurposeIntegration.AutonomousFoundationClassByCanon1303 c = false))
    : ((atom_74a76998fa6ff0f7) → ((atom_d38f49d31f58ddbb) → ((atom_1efe8d067d56502c) → ((atom_4769e6c79f70764b) → ((atom_eef96949643a6ae6) ∧ (atom_62caed9640ba70ed)))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_eef96949643a6ae6.mpr (@CanonLaw.Stage7.FoundationPurposeIntegration.competent_erection_without_ecclesial_purpose_is_insufficient c ((h_atom_74a76998fa6ff0f7.mp h_pre_0)) ((h_atom_d38f49d31f58ddbb.mp h_pre_1)) ((h_atom_1efe8d067d56502c.mp h_pre_2)) ((h_atom_4769e6c79f70764b.mp h_pre_3))).1)) ((h_atom_62caed9640ba70ed.mpr (@CanonLaw.Stage7.FoundationPurposeIntegration.competent_erection_without_ecclesial_purpose_is_insufficient c ((h_atom_74a76998fa6ff0f7.mp h_pre_0)) ((h_atom_d38f49d31f58ddbb.mp h_pre_1)) ((h_atom_1efe8d067d56502c.mp h_pre_2)) ((h_atom_4769e6c79f70764b.mp h_pre_3))).2)))

theorem stage8_map_d47a5cd74eb56ba4
    (c : CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase)
    (atom_a6bd7c07fd8a290c : Prop)
    (h_atom_a6bd7c07fd8a290c : atom_a6bd7c07fd8a290c ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.bishopConsentedToInstitute c = true))
    (atom_3fc10ea9b0cc6f80 : Prop)
    (h_atom_3fc10ea9b0cc6f80 : atom_3fc10ea9b0cc6f80 ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.clericalInstitute c = true))
    (atom_ccfd4037627fa93c : Prop)
    (h_atom_ccfd4037627fa93c : atom_ccfd4037627fa93c ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.instituteLegalRequirementsObserved c = true))
    (atom_caa3d50ea483baf5 : Prop)
    (h_atom_caa3d50ea483baf5 : atom_caa3d50ea483baf5 ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.expressWrittenChurchConstructionConsent c =
  true))
    (atom_50fa06ee81d9d633 : Prop)
    (h_atom_50fa06ee81d9d633 : atom_50fa06ee81d9d633 ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.religiousInstitute c = true))
    (atom_df585fb9eb1eae7b : Prop)
    (h_atom_df585fb9eb1eae7b : atom_df585fb9eb1eae7b ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.establishingChurch c = true))
    (atom_082497ed0770a61a : Prop)
    (h_atom_082497ed0770a61a : atom_082497ed0770a61a ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.priorHouseConsent c = true))
    (atom_fa66739d0bb94aa4 : Prop)
    (h_atom_fa66739d0bb94aa4 : atom_fa66739d0bb94aa4 ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.ChurchMinistryRightByCanon611 c = true))
    (atom_cb75ad34729f1f96 : Prop)
    (h_atom_cb75ad34729f1f96 : atom_cb75ad34729f1f96 ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.ConstructionPermissionByCanon1215 c = true))
    (atom_cf8a7e4a51964740 : Prop)
    (h_atom_cf8a7e4a51964740 : atom_cf8a7e4a51964740 ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.AdditionalHousePermissionByCanon1215 c = true))
    : ((atom_a6bd7c07fd8a290c) → ((atom_3fc10ea9b0cc6f80) → ((atom_ccfd4037627fa93c) → ((atom_caa3d50ea483baf5) → ((atom_50fa06ee81d9d633) → ((atom_df585fb9eb1eae7b) → ((atom_082497ed0770a61a) → ((atom_fa66739d0bb94aa4) ∧ ((atom_cb75ad34729f1f96) ∧ (atom_cf8a7e4a51964740)))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5 h_pre_6
  exact (And.intro ((h_atom_fa66739d0bb94aa4.mpr (@CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_and_construction_permissions_compose c ((h_atom_a6bd7c07fd8a290c.mp h_pre_0)) ((h_atom_3fc10ea9b0cc6f80.mp h_pre_1)) ((h_atom_ccfd4037627fa93c.mp h_pre_2)) ((h_atom_caa3d50ea483baf5.mp h_pre_3)) ((h_atom_50fa06ee81d9d633.mp h_pre_4)) ((h_atom_df585fb9eb1eae7b.mp h_pre_5)) ((h_atom_082497ed0770a61a.mp h_pre_6))).1)) ((And.intro ((h_atom_cb75ad34729f1f96.mpr (@CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_and_construction_permissions_compose c ((h_atom_a6bd7c07fd8a290c.mp h_pre_0)) ((h_atom_3fc10ea9b0cc6f80.mp h_pre_1)) ((h_atom_ccfd4037627fa93c.mp h_pre_2)) ((h_atom_caa3d50ea483baf5.mp h_pre_3)) ((h_atom_50fa06ee81d9d633.mp h_pre_4)) ((h_atom_df585fb9eb1eae7b.mp h_pre_5)) ((h_atom_082497ed0770a61a.mp h_pre_6))).2.1)) ((h_atom_cf8a7e4a51964740.mpr (@CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_and_construction_permissions_compose c ((h_atom_a6bd7c07fd8a290c.mp h_pre_0)) ((h_atom_3fc10ea9b0cc6f80.mp h_pre_1)) ((h_atom_ccfd4037627fa93c.mp h_pre_2)) ((h_atom_caa3d50ea483baf5.mp h_pre_3)) ((h_atom_50fa06ee81d9d633.mp h_pre_4)) ((h_atom_df585fb9eb1eae7b.mp h_pre_5)) ((h_atom_082497ed0770a61a.mp h_pre_6))).2.2)))))

theorem stage8_map_6f2df34b63d952c3
    (atom_d8d2b7bc3346d739 : Prop)
    (h_atom_d8d2b7bc3346d739 : atom_d8d2b7bc3346d739 ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.ChurchMinistryRightByCanon611
    (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "clerical-institute-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "institute-church-1") (CanonLaw.Ontology.EventId.mk "church-project-1") true
      true true false true true false) =
  true))
    (atom_cd13e78b469823fb : Prop)
    (h_atom_cd13e78b469823fb : atom_cd13e78b469823fb ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.ConstructionPermissionByCanon1215
    (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "clerical-institute-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "institute-church-1") (CanonLaw.Ontology.EventId.mk "church-project-1") true
      true true false true true false) =
  false))
    (atom_416ec51ff22ae56e : Prop)
    (h_atom_416ec51ff22ae56e : atom_416ec51ff22ae56e ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.AdditionalHousePermissionByCanon1215
    (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "clerical-institute-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "institute-church-1") (CanonLaw.Ontology.EventId.mk "church-project-1") true
      true true false true true false) =
  false))
    : ((atom_d8d2b7bc3346d739) ∧ ((atom_cd13e78b469823fb) ∧ (atom_416ec51ff22ae56e))) := by
  exact (And.intro ((h_atom_d8d2b7bc3346d739.mpr (@CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_counterexample_to_permission).1)) ((And.intro ((h_atom_cd13e78b469823fb.mpr (@CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_counterexample_to_permission).2.1)) ((h_atom_416ec51ff22ae56e.mpr (@CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_counterexample_to_permission).2.2)))))

theorem stage8_map_fbd79ab768681b22
    (c : CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase)
    (atom_a6bd7c07fd8a290c : Prop)
    (h_atom_a6bd7c07fd8a290c : atom_a6bd7c07fd8a290c ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.bishopConsentedToInstitute c = true))
    (atom_3fc10ea9b0cc6f80 : Prop)
    (h_atom_3fc10ea9b0cc6f80 : atom_3fc10ea9b0cc6f80 ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.clericalInstitute c = true))
    (atom_ccfd4037627fa93c : Prop)
    (h_atom_ccfd4037627fa93c : atom_ccfd4037627fa93c ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.instituteLegalRequirementsObserved c = true))
    (atom_c1fca3709fb95766 : Prop)
    (h_atom_c1fca3709fb95766 : atom_c1fca3709fb95766 ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.expressWrittenChurchConstructionConsent c =
  false))
    (atom_50fa06ee81d9d633 : Prop)
    (h_atom_50fa06ee81d9d633 : atom_50fa06ee81d9d633 ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.religiousInstitute c = true))
    (atom_df585fb9eb1eae7b : Prop)
    (h_atom_df585fb9eb1eae7b : atom_df585fb9eb1eae7b ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.establishingChurch c = true))
    (atom_32d07f26e190b21c : Prop)
    (h_atom_32d07f26e190b21c : atom_32d07f26e190b21c ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase.priorHouseConsent c = false))
    (atom_fa66739d0bb94aa4 : Prop)
    (h_atom_fa66739d0bb94aa4 : atom_fa66739d0bb94aa4 ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.ChurchMinistryRightByCanon611 c = true))
    (atom_13c95f3c1777309a : Prop)
    (h_atom_13c95f3c1777309a : atom_13c95f3c1777309a ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.ConstructionPermissionByCanon1215 c = false))
    (atom_ff86e4f04f1d5230 : Prop)
    (h_atom_ff86e4f04f1d5230 : atom_ff86e4f04f1d5230 ↔ (CanonLaw.Stage7.InstituteChurchPermissionIntegration.AdditionalHousePermissionByCanon1215 c = false))
    : ((atom_a6bd7c07fd8a290c) → ((atom_3fc10ea9b0cc6f80) → ((atom_ccfd4037627fa93c) → ((atom_c1fca3709fb95766) → ((atom_50fa06ee81d9d633) → ((atom_df585fb9eb1eae7b) → ((atom_32d07f26e190b21c) → ((atom_fa66739d0bb94aa4) ∧ ((atom_13c95f3c1777309a) ∧ (atom_ff86e4f04f1d5230)))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5 h_pre_6
  exact (And.intro ((h_atom_fa66739d0bb94aa4.mpr (@CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_without_church_permissions_is_insufficient c ((h_atom_a6bd7c07fd8a290c.mp h_pre_0)) ((h_atom_3fc10ea9b0cc6f80.mp h_pre_1)) ((h_atom_ccfd4037627fa93c.mp h_pre_2)) ((h_atom_c1fca3709fb95766.mp h_pre_3)) ((h_atom_50fa06ee81d9d633.mp h_pre_4)) ((h_atom_df585fb9eb1eae7b.mp h_pre_5)) ((h_atom_32d07f26e190b21c.mp h_pre_6))).1)) ((And.intro ((h_atom_13c95f3c1777309a.mpr (@CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_without_church_permissions_is_insufficient c ((h_atom_a6bd7c07fd8a290c.mp h_pre_0)) ((h_atom_3fc10ea9b0cc6f80.mp h_pre_1)) ((h_atom_ccfd4037627fa93c.mp h_pre_2)) ((h_atom_c1fca3709fb95766.mp h_pre_3)) ((h_atom_50fa06ee81d9d633.mp h_pre_4)) ((h_atom_df585fb9eb1eae7b.mp h_pre_5)) ((h_atom_32d07f26e190b21c.mp h_pre_6))).2.1)) ((h_atom_ff86e4f04f1d5230.mpr (@CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_without_church_permissions_is_insufficient c ((h_atom_a6bd7c07fd8a290c.mp h_pre_0)) ((h_atom_3fc10ea9b0cc6f80.mp h_pre_1)) ((h_atom_ccfd4037627fa93c.mp h_pre_2)) ((h_atom_c1fca3709fb95766.mp h_pre_3)) ((h_atom_50fa06ee81d9d633.mp h_pre_4)) ((h_atom_df585fb9eb1eae7b.mp h_pre_5)) ((h_atom_32d07f26e190b21c.mp h_pre_6))).2.2)))))

theorem stage8_map_3d4ee3e5be6a6e4b
    (atom_af73ae89dc682bf8 : Prop)
    (h_atom_af73ae89dc682bf8 : atom_af73ae89dc682bf8 ↔ (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionPublicationGate
    (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase.mk
      (CanonLaw.Ontology.EventId.mk "adaptation-edition-1")
      CanonLaw.Stage7.LiturgicalEditionIntegration.EditionKind.adaptation true true true false true true true) =
  true))
    (atom_f400dcbacb2c5f4d : Prop)
    (h_atom_f400dcbacb2c5f4d : atom_f400dcbacb2c5f4d ↔ (CanonLaw.BookIV.Canon838.translationPublicationGate
    (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase.conferenceApprovesTranslation
      (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase.mk
        (CanonLaw.Ontology.EventId.mk "adaptation-edition-1")
        CanonLaw.Stage7.LiturgicalEditionIntegration.EditionKind.adaptation true true true false true true true))
    (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase.romanConfirmsTranslation
      (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase.mk
        (CanonLaw.Ontology.EventId.mk "adaptation-edition-1")
        CanonLaw.Stage7.LiturgicalEditionIntegration.EditionKind.adaptation true true true false true true true)) =
  false))
    : ((atom_af73ae89dc682bf8) ∧ (atom_f400dcbacb2c5f4d)) := by
  exact (And.intro ((h_atom_af73ae89dc682bf8.mpr (@CanonLaw.Stage7.LiturgicalEditionIntegration.adaptation_recognition_is_not_translation_confirmation).1)) ((h_atom_f400dcbacb2c5f4d.mpr (@CanonLaw.Stage7.LiturgicalEditionIntegration.adaptation_recognition_is_not_translation_confirmation).2)))

theorem stage8_map_c332686bb2890522
    (atom_9a8f99fc1e7573b1 : Prop)
    (h_atom_9a8f99fc1e7573b1 : atom_9a8f99fc1e7573b1 ↔ (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionPublicationGate
    (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase.mk
      (CanonLaw.Ontology.EventId.mk "adaptation-edition-2")
      CanonLaw.Stage7.LiturgicalEditionIntegration.EditionKind.adaptation true true false false true true false) =
  false))
    : (atom_9a8f99fc1e7573b1) := by
  exact (h_atom_9a8f99fc1e7573b1.mpr (@CanonLaw.Stage7.LiturgicalEditionIntegration.adaptation_without_recognition_is_blocked))

theorem stage8_map_fb3eda475e53c207
    (atom_231630e2101cf0e9 : Prop)
    (h_atom_231630e2101cf0e9 : atom_231630e2101cf0e9 ↔ (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionPublicationGate
    (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase.mk
      (CanonLaw.Ontology.EventId.mk "translation-edition-1")
      CanonLaw.Stage7.LiturgicalEditionIntegration.EditionKind.translation true true true true false false false) =
  true))
    : (atom_231630e2101cf0e9) := by
  exact (h_atom_231630e2101cf0e9.mpr (@CanonLaw.Stage7.LiturgicalEditionIntegration.approved_translation_uses_both_books))

theorem stage8_map_36affdadc004915f
    (e : CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase)
    (atom_afb9e5c824948fcf : Prop)
    (h_atom_afb9e5c824948fcf : atom_afb9e5c824948fcf ↔ (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase.kind e =
  CanonLaw.Stage7.LiturgicalEditionIntegration.EditionKind.translation))
    (atom_10d3ff55ab86aafd : Prop)
    (h_atom_10d3ff55ab86aafd : atom_10d3ff55ab86aafd ↔ (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionPublicationGate e = true))
    (atom_78fabdf69ac9efe0 : Prop)
    (h_atom_78fabdf69ac9efe0 : atom_78fabdf69ac9efe0 ↔ (CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase.romanConfirmsTranslation e = true))
    : ((atom_afb9e5c824948fcf) → ((atom_10d3ff55ab86aafd) → (atom_78fabdf69ac9efe0))) := by
  intro h_pre_0 h_pre_1
  exact (h_atom_78fabdf69ac9efe0.mpr (@CanonLaw.Stage7.LiturgicalEditionIntegration.translation_publication_gate_requires_roman_confirmation e ((h_atom_afb9e5c824948fcf.mp h_pre_0)) ((h_atom_10d3ff55ab86aafd.mp h_pre_1))))

theorem stage8_map_6429f993852fbc3e
    (c : CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase)
    (atom_15d7695725cffcff : Prop)
    (h_atom_15d7695725cffcff : atom_15d7695725cffcff ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.canon535StatusSubject c =
  CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.canon1133MarriageParty c))
    (atom_e96f9720ce11ee5d : Prop)
    (h_atom_e96f9720ce11ee5d : atom_e96f9720ce11ee5d ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.canon535RecordedEvent c =
  CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.canon1133MarriageEvent c))
    (atom_25baa91d73aaa16a : Prop)
    (h_atom_25baa91d73aaa16a : atom_25baa91d73aaa16a ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.baptismRegisterExists c = true))
    (atom_aad2b1cebdc3c467 : Prop)
    (h_atom_aad2b1cebdc3c467 : atom_aad2b1cebdc3c467 ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.marriageIsSecret c = false))
    (atom_d4fc47fa93fa3c5c : Prop)
    (h_atom_d4fc47fa93fa3c5c : atom_d4fc47fa93fa3c5c ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.OrdinaryStatusRegisterDutyByCanon535 c = true))
    (atom_d6bfa6fbf3ba3a05 : Prop)
    (h_atom_d6bfa6fbf3ba3a05 : atom_d6bfa6fbf3ba3a05 ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.SecretMarriageRegisterDutyByCanon1133 c = false))
    : ((atom_15d7695725cffcff) → ((atom_e96f9720ce11ee5d) → ((atom_25baa91d73aaa16a) → ((atom_aad2b1cebdc3c467) → ((atom_15d7695725cffcff) ∧ ((atom_e96f9720ce11ee5d) ∧ ((atom_d4fc47fa93fa3c5c) ∧ (atom_d6bfa6fbf3ba3a05)))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_15d7695725cffcff.mpr (@CanonLaw.Stage7.MarriageRegisterIntegration.ordinary_marriage_uses_status_register_route c ((h_atom_15d7695725cffcff.mp h_pre_0)) ((h_atom_e96f9720ce11ee5d.mp h_pre_1)) ((h_atom_25baa91d73aaa16a.mp h_pre_2)) ((h_atom_aad2b1cebdc3c467.mp h_pre_3))).1)) ((And.intro ((h_atom_e96f9720ce11ee5d.mpr (@CanonLaw.Stage7.MarriageRegisterIntegration.ordinary_marriage_uses_status_register_route c ((h_atom_15d7695725cffcff.mp h_pre_0)) ((h_atom_e96f9720ce11ee5d.mp h_pre_1)) ((h_atom_25baa91d73aaa16a.mp h_pre_2)) ((h_atom_aad2b1cebdc3c467.mp h_pre_3))).2.1)) ((And.intro ((h_atom_d4fc47fa93fa3c5c.mpr (@CanonLaw.Stage7.MarriageRegisterIntegration.ordinary_marriage_uses_status_register_route c ((h_atom_15d7695725cffcff.mp h_pre_0)) ((h_atom_e96f9720ce11ee5d.mp h_pre_1)) ((h_atom_25baa91d73aaa16a.mp h_pre_2)) ((h_atom_aad2b1cebdc3c467.mp h_pre_3))).2.2.1)) ((h_atom_d6bfa6fbf3ba3a05.mpr (@CanonLaw.Stage7.MarriageRegisterIntegration.ordinary_marriage_uses_status_register_route c ((h_atom_15d7695725cffcff.mp h_pre_0)) ((h_atom_e96f9720ce11ee5d.mp h_pre_1)) ((h_atom_25baa91d73aaa16a.mp h_pre_2)) ((h_atom_aad2b1cebdc3c467.mp h_pre_3))).2.2.2)))))))

theorem stage8_map_a0549bbf060ee77e
    (atom_36f4deae05da491b : Prop)
    (h_atom_36f4deae05da491b : atom_36f4deae05da491b ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.canon535StatusSubject
    (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "parish-3")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-in-secret-marriage-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-in-secret-marriage-1")
      (CanonLaw.Ontology.EventId.mk "secret-marriage-1") (CanonLaw.Ontology.EventId.mk "secret-marriage-1") true true) =
  CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.canon1133MarriageParty
    (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "parish-3")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-in-secret-marriage-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-in-secret-marriage-1")
      (CanonLaw.Ontology.EventId.mk "secret-marriage-1") (CanonLaw.Ontology.EventId.mk "secret-marriage-1") true true)))
    (atom_c302fdf54d6c5d7a : Prop)
    (h_atom_c302fdf54d6c5d7a : atom_c302fdf54d6c5d7a ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.canon535RecordedEvent
    (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "parish-3")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-in-secret-marriage-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-in-secret-marriage-1")
      (CanonLaw.Ontology.EventId.mk "secret-marriage-1") (CanonLaw.Ontology.EventId.mk "secret-marriage-1") true true) =
  CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.canon1133MarriageEvent
    (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "parish-3")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-in-secret-marriage-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-in-secret-marriage-1")
      (CanonLaw.Ontology.EventId.mk "secret-marriage-1") (CanonLaw.Ontology.EventId.mk "secret-marriage-1") true true)))
    (atom_1fe5dfee99d0d77c : Prop)
    (h_atom_1fe5dfee99d0d77c : atom_1fe5dfee99d0d77c ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.OrdinaryStatusRegisterDutyByCanon535
    (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "parish-3")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-in-secret-marriage-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-in-secret-marriage-1")
      (CanonLaw.Ontology.EventId.mk "secret-marriage-1") (CanonLaw.Ontology.EventId.mk "secret-marriage-1") true true) =
  false))
    (atom_21e9fe954a8bd5ec : Prop)
    (h_atom_21e9fe954a8bd5ec : atom_21e9fe954a8bd5ec ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.SecretMarriageRegisterDutyByCanon1133
    (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.mk
      (CanonLaw.Ontology.JuridicPersonId.mk "parish-3")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-in-secret-marriage-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "person-in-secret-marriage-1")
      (CanonLaw.Ontology.EventId.mk "secret-marriage-1") (CanonLaw.Ontology.EventId.mk "secret-marriage-1") true true) =
  true))
    : ((atom_36f4deae05da491b) ∧ ((atom_c302fdf54d6c5d7a) ∧ ((atom_1fe5dfee99d0d77c) ∧ (atom_21e9fe954a8bd5ec)))) := by
  exact (And.intro ((h_atom_36f4deae05da491b.mpr (@CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_counterexample_to_ordinary_route).1)) ((And.intro ((h_atom_c302fdf54d6c5d7a.mpr (@CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_counterexample_to_ordinary_route).2.1)) ((And.intro ((h_atom_1fe5dfee99d0d77c.mpr (@CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_counterexample_to_ordinary_route).2.2.1)) ((h_atom_21e9fe954a8bd5ec.mpr (@CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_counterexample_to_ordinary_route).2.2.2)))))))

theorem stage8_map_392da93906e4dcdd
    (c : CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase)
    (atom_15d7695725cffcff : Prop)
    (h_atom_15d7695725cffcff : atom_15d7695725cffcff ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.canon535StatusSubject c =
  CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.canon1133MarriageParty c))
    (atom_e96f9720ce11ee5d : Prop)
    (h_atom_e96f9720ce11ee5d : atom_e96f9720ce11ee5d ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.canon535RecordedEvent c =
  CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.canon1133MarriageEvent c))
    (atom_25baa91d73aaa16a : Prop)
    (h_atom_25baa91d73aaa16a : atom_25baa91d73aaa16a ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.baptismRegisterExists c = true))
    (atom_9d1ee5e630083299 : Prop)
    (h_atom_9d1ee5e630083299 : atom_9d1ee5e630083299 ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase.marriageIsSecret c = true))
    (atom_21b379e85570d183 : Prop)
    (h_atom_21b379e85570d183 : atom_21b379e85570d183 ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.OrdinaryStatusRegisterDutyByCanon535 c = false))
    (atom_881e1227bd4e2dbf : Prop)
    (h_atom_881e1227bd4e2dbf : atom_881e1227bd4e2dbf ↔ (CanonLaw.Stage7.MarriageRegisterIntegration.SecretMarriageRegisterDutyByCanon1133 c = true))
    : ((atom_15d7695725cffcff) → ((atom_e96f9720ce11ee5d) → ((atom_25baa91d73aaa16a) → ((atom_9d1ee5e630083299) → ((atom_15d7695725cffcff) ∧ ((atom_e96f9720ce11ee5d) ∧ ((atom_21b379e85570d183) ∧ (atom_881e1227bd4e2dbf)))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_15d7695725cffcff.mpr (@CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_uses_only_special_register_route c ((h_atom_15d7695725cffcff.mp h_pre_0)) ((h_atom_e96f9720ce11ee5d.mp h_pre_1)) ((h_atom_25baa91d73aaa16a.mp h_pre_2)) ((h_atom_9d1ee5e630083299.mp h_pre_3))).1)) ((And.intro ((h_atom_e96f9720ce11ee5d.mpr (@CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_uses_only_special_register_route c ((h_atom_15d7695725cffcff.mp h_pre_0)) ((h_atom_e96f9720ce11ee5d.mp h_pre_1)) ((h_atom_25baa91d73aaa16a.mp h_pre_2)) ((h_atom_9d1ee5e630083299.mp h_pre_3))).2.1)) ((And.intro ((h_atom_21b379e85570d183.mpr (@CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_uses_only_special_register_route c ((h_atom_15d7695725cffcff.mp h_pre_0)) ((h_atom_e96f9720ce11ee5d.mp h_pre_1)) ((h_atom_25baa91d73aaa16a.mp h_pre_2)) ((h_atom_9d1ee5e630083299.mp h_pre_3))).2.2.1)) ((h_atom_881e1227bd4e2dbf.mpr (@CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_uses_only_special_register_route c ((h_atom_15d7695725cffcff.mp h_pre_0)) ((h_atom_e96f9720ce11ee5d.mp h_pre_1)) ((h_atom_25baa91d73aaa16a.mp h_pre_2)) ((h_atom_9d1ee5e630083299.mp h_pre_3))).2.2.2)))))))

theorem stage8_map_1f591fb33aec3807
    (c : CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase)
    (atom_263b3979997b97fc : Prop)
    (h_atom_263b3979997b97fc : atom_263b3979997b97fc ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase.piousFoundationObligations c = true))
    (atom_4878f54b30cf425c : Prop)
    (h_atom_4878f54b30cf425c : atom_4878f54b30cf425c ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase.includesMassOfferings c = true))
    (atom_6d2912dfdc6bb122 : Prop)
    (h_atom_6d2912dfdc6bb122 : atom_6d2912dfdc6bb122 ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase.regularlyReceivesMassOfferings c = false))
    (atom_9c9c10cf4b36824c : Prop)
    (h_atom_9c9c10cf4b36824c : atom_9c9c10cf4b36824c ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.FoundationRecordDutyByCanon1307 c = true))
    (atom_ae691d880462866a : Prop)
    (h_atom_ae691d880462866a : atom_ae691d880462866a ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.MassOfferingRegisterDutyByCanon958 c = false))
    : ((atom_263b3979997b97fc) → ((atom_4878f54b30cf425c) → ((atom_6d2912dfdc6bb122) → ((atom_9c9c10cf4b36824c) ∧ (atom_ae691d880462866a))))) := by
  intro h_pre_0 h_pre_1 h_pre_2
  exact (And.intro ((h_atom_9c9c10cf4b36824c.mpr (@CanonLaw.Stage7.OfferingRecordsIntegration.foundation_record_does_not_imply_mass_register c ((h_atom_263b3979997b97fc.mp h_pre_0)) ((h_atom_4878f54b30cf425c.mp h_pre_1)) ((h_atom_6d2912dfdc6bb122.mp h_pre_2))).1)) ((h_atom_ae691d880462866a.mpr (@CanonLaw.Stage7.OfferingRecordsIntegration.foundation_record_does_not_imply_mass_register c ((h_atom_263b3979997b97fc.mp h_pre_0)) ((h_atom_4878f54b30cf425c.mp h_pre_1)) ((h_atom_6d2912dfdc6bb122.mp h_pre_2))).2)))

theorem stage8_map_3d4360d35817b9c6
    (atom_86251918d10aa90e : Prop)
    (h_atom_86251918d10aa90e : atom_86251918d10aa90e ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.FoundationRecordDutyByCanon1307
    (CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "rector-2") (CanonLaw.Ontology.JuridicPersonId.mk "institution-2")
      (CanonLaw.Ontology.EventId.mk "record-year-1") true true true true) =
  true))
    (atom_ab546186b2df677a : Prop)
    (h_atom_ab546186b2df677a : atom_ab546186b2df677a ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.MassOfferingRegisterDutyByCanon958
    (CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "rector-2") (CanonLaw.Ontology.JuridicPersonId.mk "institution-2")
      (CanonLaw.Ontology.EventId.mk "record-year-1") true true true true) =
  true))
    (atom_51cfbc004bf7ad0e : Prop)
    (h_atom_51cfbc004bf7ad0e : atom_51cfbc004bf7ad0e ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.AnnualOfferingRegisterInspectionByCanon958
    (CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "rector-2") (CanonLaw.Ontology.JuridicPersonId.mk "institution-2")
      (CanonLaw.Ontology.EventId.mk "record-year-1") true true true true) =
  true))
    : ((atom_86251918d10aa90e) ∧ ((atom_ab546186b2df677a) ∧ (atom_51cfbc004bf7ad0e))) := by
  exact (And.intro ((h_atom_86251918d10aa90e.mpr (@CanonLaw.Stage7.OfferingRecordsIntegration.mass_offering_records_positive_case).1)) ((And.intro ((h_atom_ab546186b2df677a.mpr (@CanonLaw.Stage7.OfferingRecordsIntegration.mass_offering_records_positive_case).2.1)) ((h_atom_51cfbc004bf7ad0e.mpr (@CanonLaw.Stage7.OfferingRecordsIntegration.mass_offering_records_positive_case).2.2)))))

theorem stage8_map_325b1bb5efe19acb
    (c : CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase)
    (atom_263b3979997b97fc : Prop)
    (h_atom_263b3979997b97fc : atom_263b3979997b97fc ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase.piousFoundationObligations c = true))
    (atom_4878f54b30cf425c : Prop)
    (h_atom_4878f54b30cf425c : atom_4878f54b30cf425c ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase.includesMassOfferings c = true))
    (atom_78690dcf00a8bdd8 : Prop)
    (h_atom_78690dcf00a8bdd8 : atom_78690dcf00a8bdd8 ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase.regularlyReceivesMassOfferings c = true))
    (atom_d1680fe81c397b25 : Prop)
    (h_atom_d1680fe81c397b25 : atom_d1680fe81c397b25 ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase.ordinaryOrDelegateInspects c = true))
    (atom_9c9c10cf4b36824c : Prop)
    (h_atom_9c9c10cf4b36824c : atom_9c9c10cf4b36824c ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.FoundationRecordDutyByCanon1307 c = true))
    (atom_3502a4159833badd : Prop)
    (h_atom_3502a4159833badd : atom_3502a4159833badd ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.MassOfferingRegisterDutyByCanon958 c = true))
    (atom_91442413e1aee625 : Prop)
    (h_atom_91442413e1aee625 : atom_91442413e1aee625 ↔ (CanonLaw.Stage7.OfferingRecordsIntegration.AnnualOfferingRegisterInspectionByCanon958 c = true))
    : ((atom_263b3979997b97fc) → ((atom_4878f54b30cf425c) → ((atom_78690dcf00a8bdd8) → ((atom_d1680fe81c397b25) → ((atom_9c9c10cf4b36824c) ∧ ((atom_3502a4159833badd) ∧ (atom_91442413e1aee625))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_9c9c10cf4b36824c.mpr (@CanonLaw.Stage7.OfferingRecordsIntegration.mass_offerings_receive_both_record_routes c ((h_atom_263b3979997b97fc.mp h_pre_0)) ((h_atom_4878f54b30cf425c.mp h_pre_1)) ((h_atom_78690dcf00a8bdd8.mp h_pre_2)) ((h_atom_d1680fe81c397b25.mp h_pre_3))).1)) ((And.intro ((h_atom_3502a4159833badd.mpr (@CanonLaw.Stage7.OfferingRecordsIntegration.mass_offerings_receive_both_record_routes c ((h_atom_263b3979997b97fc.mp h_pre_0)) ((h_atom_4878f54b30cf425c.mp h_pre_1)) ((h_atom_78690dcf00a8bdd8.mp h_pre_2)) ((h_atom_d1680fe81c397b25.mp h_pre_3))).2.1)) ((h_atom_91442413e1aee625.mpr (@CanonLaw.Stage7.OfferingRecordsIntegration.mass_offerings_receive_both_record_routes c ((h_atom_263b3979997b97fc.mp h_pre_0)) ((h_atom_4878f54b30cf425c.mp h_pre_1)) ((h_atom_78690dcf00a8bdd8.mp h_pre_2)) ((h_atom_d1680fe81c397b25.mp h_pre_3))).2.2)))))

theorem stage8_map_56befb7fdf40af4e
    (c : CanonLaw.Stage7.OrdinaryClassificationIntegration.ChurchJurisdictionCase)
    (atom_9ee998ae6938f725 : Prop)
    (h_atom_9ee998ae6938f725 : atom_9ee998ae6938f725 ↔ (CanonLaw.Stage7.OrdinaryClassificationIntegration.ChurchJurisdictionCase.equivalentChurchHead c = true))
    (atom_0b77b1d247658e09 : Prop)
    (h_atom_0b77b1d247658e09 : atom_0b77b1d247658e09 ↔ (CanonLaw.Stage7.OrdinaryClassificationIntegration.ChurchJurisdictionCase.contraryIndication c = true))
    (atom_88b324abd05d18cf : Prop)
    (h_atom_88b324abd05d18cf : atom_88b324abd05d18cf ↔ (CanonLaw.Stage7.OrdinaryClassificationIntegration.OrdinaryByCanon134 c = true))
    (atom_7dd925675a7a9d93 : Prop)
    (h_atom_7dd925675a7a9d93 : atom_7dd925675a7a9d93 ↔ (CanonLaw.Stage7.OrdinaryClassificationIntegration.ParticularChurchAnalogueByCanon368 c = false))
    : ((atom_9ee998ae6938f725) → ((atom_0b77b1d247658e09) → ((atom_88b324abd05d18cf) ∧ (atom_7dd925675a7a9d93)))) := by
  intro h_pre_0 h_pre_1
  exact (And.intro ((h_atom_88b324abd05d18cf.mpr (@CanonLaw.Stage7.OrdinaryClassificationIntegration.contrary_indication_blocks_only_default_analogy c ((h_atom_9ee998ae6938f725.mp h_pre_0)) ((h_atom_0b77b1d247658e09.mp h_pre_1))).1)) ((h_atom_7dd925675a7a9d93.mpr (@CanonLaw.Stage7.OrdinaryClassificationIntegration.contrary_indication_blocks_only_default_analogy c ((h_atom_9ee998ae6938f725.mp h_pre_0)) ((h_atom_0b77b1d247658e09.mp h_pre_1))).2)))

theorem stage8_map_33105c072f1994ae
    (atom_158bf03a0187ff76 : Prop)
    (h_atom_158bf03a0187ff76 : atom_158bf03a0187ff76 ↔ (CanonLaw.Stage7.OrdinaryClassificationIntegration.OrdinaryByCanon134
    (CanonLaw.Stage7.OrdinaryClassificationIntegration.ChurchJurisdictionCase.mk
      (CanonLaw.Ontology.JurisdictionId.mk "church-jurisdiction-1")
      (CanonLaw.Ontology.EventId.mk "classification-event-1") false false true false false false false false) =
  true))
    (atom_b2be22e5458e7256 : Prop)
    (h_atom_b2be22e5458e7256 : atom_b2be22e5458e7256 ↔ (CanonLaw.Stage7.OrdinaryClassificationIntegration.ParticularChurchAnalogueByCanon368
    (CanonLaw.Stage7.OrdinaryClassificationIntegration.ChurchJurisdictionCase.mk
      (CanonLaw.Ontology.JurisdictionId.mk "church-jurisdiction-1")
      (CanonLaw.Ontology.EventId.mk "classification-event-1") false false true false false false false false) =
  true))
    : ((atom_158bf03a0187ff76) ∧ (atom_b2be22e5458e7256)) := by
  exact (And.intro ((h_atom_158bf03a0187ff76.mpr (@CanonLaw.Stage7.OrdinaryClassificationIntegration.equivalent_head_positive_case).1)) ((h_atom_b2be22e5458e7256.mpr (@CanonLaw.Stage7.OrdinaryClassificationIntegration.equivalent_head_positive_case).2)))

theorem stage8_map_f995ebb6ee77585a
    (c : CanonLaw.Stage7.OrdinaryClassificationIntegration.ChurchJurisdictionCase)
    (atom_9ee998ae6938f725 : Prop)
    (h_atom_9ee998ae6938f725 : atom_9ee998ae6938f725 ↔ (CanonLaw.Stage7.OrdinaryClassificationIntegration.ChurchJurisdictionCase.equivalentChurchHead c = true))
    (atom_b0130ec4b154cd29 : Prop)
    (h_atom_b0130ec4b154cd29 : atom_b0130ec4b154cd29 ↔ (CanonLaw.Stage7.OrdinaryClassificationIntegration.ChurchJurisdictionCase.contraryIndication c = false))
    (atom_88b324abd05d18cf : Prop)
    (h_atom_88b324abd05d18cf : atom_88b324abd05d18cf ↔ (CanonLaw.Stage7.OrdinaryClassificationIntegration.OrdinaryByCanon134 c = true))
    (atom_969862bba100d0c4 : Prop)
    (h_atom_969862bba100d0c4 : atom_969862bba100d0c4 ↔ (CanonLaw.Stage7.OrdinaryClassificationIntegration.ParticularChurchAnalogueByCanon368 c = true))
    : ((atom_9ee998ae6938f725) → ((atom_b0130ec4b154cd29) → ((atom_88b324abd05d18cf) ∧ (atom_969862bba100d0c4)))) := by
  intro h_pre_0 h_pre_1
  exact (And.intro ((h_atom_88b324abd05d18cf.mpr (@CanonLaw.Stage7.OrdinaryClassificationIntegration.equivalent_head_positive_joint_classification c ((h_atom_9ee998ae6938f725.mp h_pre_0)) ((h_atom_b0130ec4b154cd29.mp h_pre_1))).1)) ((h_atom_969862bba100d0c4.mpr (@CanonLaw.Stage7.OrdinaryClassificationIntegration.equivalent_head_positive_joint_classification c ((h_atom_9ee998ae6938f725.mp h_pre_0)) ((h_atom_b0130ec4b154cd29.mp h_pre_1))).2)))

theorem stage8_map_304aca9f1f28b1c1
    (c : CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase)
    (atom_41d0f46347662021 : Prop)
    (h_atom_41d0f46347662021 : atom_41d0f46347662021 ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase.isDiocesanBishop c = true))
    (atom_8763c7d6212dd86f : Prop)
    (h_atom_8763c7d6212dd86f : atom_8763c7d6212dd86f ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase.entrustedDiocese c = true))
    (atom_dd6da74377bee0db : Prop)
    (h_atom_dd6da74377bee0db : atom_dd6da74377bee0db ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase.pastoralMatter c = true))
    (atom_f18fe6fcc5aeafc9 : Prop)
    (h_atom_f18fe6fcc5aeafc9 : atom_f18fe6fcc5aeafc9 ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase.reservedElsewhere c = false))
    (atom_ed94170bd24f6d63 : Prop)
    (h_atom_ed94170bd24f6d63 : atom_ed94170bd24f6d63 ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.NamedCompetenceByCanon134 c = true))
    (atom_254dcd583438e405 : Prop)
    (h_atom_254dcd583438e405 : atom_254dcd583438e405 ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.LocalOrdinaryPowerByCanon381 c = true))
    : ((atom_41d0f46347662021) → ((atom_8763c7d6212dd86f) → ((atom_dd6da74377bee0db) → ((atom_f18fe6fcc5aeafc9) → ((atom_ed94170bd24f6d63) ∧ (atom_254dcd583438e405)))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_ed94170bd24f6d63.mpr (@CanonLaw.Stage7.OrdinaryCompetenceIntegration.diocesan_competence_and_local_conditions_establish_power c ((h_atom_41d0f46347662021.mp h_pre_0)) ((h_atom_8763c7d6212dd86f.mp h_pre_1)) ((h_atom_dd6da74377bee0db.mp h_pre_2)) ((h_atom_f18fe6fcc5aeafc9.mp h_pre_3))).1)) ((h_atom_254dcd583438e405.mpr (@CanonLaw.Stage7.OrdinaryCompetenceIntegration.diocesan_competence_and_local_conditions_establish_power c ((h_atom_41d0f46347662021.mp h_pre_0)) ((h_atom_8763c7d6212dd86f.mp h_pre_1)) ((h_atom_dd6da74377bee0db.mp h_pre_2)) ((h_atom_f18fe6fcc5aeafc9.mp h_pre_3))).2)))

theorem stage8_map_af87ecdcb44c731e
    (atom_aa9abfd3d6319826 : Prop)
    (h_atom_aa9abfd3d6319826 : atom_aa9abfd3d6319826 ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.NamedCompetenceByCanon134
    (CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "bishop-1") (CanonLaw.Ontology.JurisdictionId.mk "diocese-1")
      (CanonLaw.Ontology.EventId.mk "pastoral-act-1") true false false false true true false) =
  true))
    (atom_bfc7d00c2f6a6f87 : Prop)
    (h_atom_bfc7d00c2f6a6f87 : atom_bfc7d00c2f6a6f87 ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.LocalOrdinaryPowerByCanon381
    (CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "bishop-1") (CanonLaw.Ontology.JurisdictionId.mk "diocese-1")
      (CanonLaw.Ontology.EventId.mk "pastoral-act-1") true false false false true true false) =
  true))
    : ((atom_aa9abfd3d6319826) ∧ (atom_bfc7d00c2f6a6f87)) := by
  exact (And.intro ((h_atom_aa9abfd3d6319826.mpr (@CanonLaw.Stage7.OrdinaryCompetenceIntegration.diocesan_ordinary_positive_case).1)) ((h_atom_bfc7d00c2f6a6f87.mpr (@CanonLaw.Stage7.OrdinaryCompetenceIntegration.diocesan_ordinary_positive_case).2)))

theorem stage8_map_20ee90dfc7d7b991
    (c : CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase)
    (atom_41d0f46347662021 : Prop)
    (h_atom_41d0f46347662021 : atom_41d0f46347662021 ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase.isDiocesanBishop c = true))
    (atom_8763c7d6212dd86f : Prop)
    (h_atom_8763c7d6212dd86f : atom_8763c7d6212dd86f ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase.entrustedDiocese c = true))
    (atom_dd6da74377bee0db : Prop)
    (h_atom_dd6da74377bee0db : atom_dd6da74377bee0db ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase.pastoralMatter c = true))
    (atom_2c4b6e9bf222d283 : Prop)
    (h_atom_2c4b6e9bf222d283 : atom_2c4b6e9bf222d283 ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase.reservedElsewhere c = true))
    (atom_ed94170bd24f6d63 : Prop)
    (h_atom_ed94170bd24f6d63 : atom_ed94170bd24f6d63 ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.NamedCompetenceByCanon134 c = true))
    (atom_01b0690098e3bafa : Prop)
    (h_atom_01b0690098e3bafa : atom_01b0690098e3bafa ↔ (CanonLaw.Stage7.OrdinaryCompetenceIntegration.LocalOrdinaryPowerByCanon381 c = false))
    : ((atom_41d0f46347662021) → ((atom_8763c7d6212dd86f) → ((atom_dd6da74377bee0db) → ((atom_2c4b6e9bf222d283) → ((atom_ed94170bd24f6d63) ∧ (atom_01b0690098e3bafa)))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_ed94170bd24f6d63.mpr (@CanonLaw.Stage7.OrdinaryCompetenceIntegration.reservation_blocks_local_power_despite_named_competence c ((h_atom_41d0f46347662021.mp h_pre_0)) ((h_atom_8763c7d6212dd86f.mp h_pre_1)) ((h_atom_dd6da74377bee0db.mp h_pre_2)) ((h_atom_2c4b6e9bf222d283.mp h_pre_3))).1)) ((h_atom_01b0690098e3bafa.mpr (@CanonLaw.Stage7.OrdinaryCompetenceIntegration.reservation_blocks_local_power_despite_named_competence c ((h_atom_41d0f46347662021.mp h_pre_0)) ((h_atom_8763c7d6212dd86f.mp h_pre_1)) ((h_atom_dd6da74377bee0db.mp h_pre_2)) ((h_atom_2c4b6e9bf222d283.mp h_pre_3))).2)))

theorem stage8_map_9ae02135d27cc81c
    (c : CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase)
    (atom_c4f2b91b21424d53 : Prop)
    (h_atom_c4f2b91b21424d53 : atom_c4f2b91b21424d53 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.isPastor c = true))
    (atom_2a16df3436c9c14a : Prop)
    (h_atom_2a16df3436c9c14a : atom_2a16df3436c9c14a ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.entrustedParish c = true))
    (atom_b06fae787ad8345c : Prop)
    (h_atom_b06fae787ad8345c : atom_b06fae787ad8345c ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.exceedsOrdinaryLimits c = true))
    (atom_a6e909b5b58b4657 : Prop)
    (h_atom_a6e909b5b58b4657 : atom_a6e909b5b58b4657 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.hasPriorWrittenFaculty c = false))
    (atom_190f0a28f9dd6ed1 : Prop)
    (h_atom_190f0a28f9dd6ed1 : atom_190f0a28f9dd6ed1 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsDutyByCanon532 c = true))
    (atom_8ab991a9ccd36178 : Prop)
    (h_atom_8ab991a9ccd36178 : atom_8ab991a9ccd36178 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ExtraordinaryActInvalidByCanon1281 c = true))
    : ((atom_c4f2b91b21424d53) → ((atom_2a16df3436c9c14a) → ((atom_b06fae787ad8345c) → ((atom_a6e909b5b58b4657) → ((atom_190f0a28f9dd6ed1) ∧ (atom_8ab991a9ccd36178)))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_190f0a28f9dd6ed1.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.administration_duty_does_not_validate_extraordinary_act c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_b06fae787ad8345c.mp h_pre_2)) ((h_atom_a6e909b5b58b4657.mp h_pre_3))).1)) ((h_atom_8ab991a9ccd36178.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.administration_duty_does_not_validate_extraordinary_act c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_b06fae787ad8345c.mp h_pre_2)) ((h_atom_a6e909b5b58b4657.mp h_pre_3))).2)))

theorem stage8_map_ee8f1ee76d4d0726
    (c : CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase)
    (atom_c4f2b91b21424d53 : Prop)
    (h_atom_c4f2b91b21424d53 : atom_c4f2b91b21424d53 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.isPastor c = true))
    (atom_2a16df3436c9c14a : Prop)
    (h_atom_2a16df3436c9c14a : atom_2a16df3436c9c14a ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.entrustedParish c = true))
    (atom_4500cf1dae180191 : Prop)
    (h_atom_4500cf1dae180191 : atom_4500cf1dae180191 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.publicJuridicPersonLitigation c = true))
    (atom_d70265521cb6079d : Prop)
    (h_atom_d70265521cb6079d : atom_d70265521cb6079d ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.ordinaryGaveWrittenLitigationPermission c = false))
    (atom_190f0a28f9dd6ed1 : Prop)
    (h_atom_190f0a28f9dd6ed1 : atom_190f0a28f9dd6ed1 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsDutyByCanon532 c = true))
    (atom_81298713189c3da6 : Prop)
    (h_atom_81298713189c3da6 : atom_81298713189c3da6 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.CivilLitigationPermissionByCanon1288 c = false))
    : ((atom_c4f2b91b21424d53) → ((atom_2a16df3436c9c14a) → ((atom_4500cf1dae180191) → ((atom_d70265521cb6079d) → ((atom_190f0a28f9dd6ed1) ∧ (atom_81298713189c3da6)))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_190f0a28f9dd6ed1.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_administration_does_not_grant_litigation_permission c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_4500cf1dae180191.mp h_pre_2)) ((h_atom_d70265521cb6079d.mp h_pre_3))).1)) ((h_atom_81298713189c3da6.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_administration_does_not_grant_litigation_permission c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_4500cf1dae180191.mp h_pre_2)) ((h_atom_d70265521cb6079d.mp h_pre_3))).2)))

theorem stage8_map_0c8b8a236db17b07
    (c : CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase)
    (atom_c4f2b91b21424d53 : Prop)
    (h_atom_c4f2b91b21424d53 : atom_c4f2b91b21424d53 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.isPastor c = true))
    (atom_2a16df3436c9c14a : Prop)
    (h_atom_2a16df3436c9c14a : atom_2a16df3436c9c14a ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.entrustedParish c = true))
    (atom_e603ddcb11536a68 : Prop)
    (h_atom_e603ddcb11536a68 : atom_e603ddcb11536a68 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.employsWorkers c = true))
    (atom_190f0a28f9dd6ed1 : Prop)
    (h_atom_190f0a28f9dd6ed1 : atom_190f0a28f9dd6ed1 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsDutyByCanon532 c = true))
    (atom_31ce05950c0ab905 : Prop)
    (h_atom_31ce05950c0ab905 : atom_31ce05950c0ab905 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.WorkerDutiesByCanon1286 c = true))
    : ((atom_c4f2b91b21424d53) → ((atom_2a16df3436c9c14a) → ((atom_e603ddcb11536a68) → ((atom_190f0a28f9dd6ed1) ∧ (atom_31ce05950c0ab905))))) := by
  intro h_pre_0 h_pre_1 h_pre_2
  exact (And.intro ((h_atom_190f0a28f9dd6ed1.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_administration_with_workers_has_labor_duties c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_e603ddcb11536a68.mp h_pre_2))).1)) ((h_atom_31ce05950c0ab905.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_administration_with_workers_has_labor_duties c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_e603ddcb11536a68.mp h_pre_2))).2)))

theorem stage8_map_0ccc4c11acb68446
    (atom_6cad69d991ab31d9 : Prop)
    (h_atom_6cad69d991ab31d9 : atom_6cad69d991ab31d9 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsDutyByCanon532
    (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.mk (CanonLaw.Ontology.PhysicalPersonId.mk "pastor-admin-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "parish-goods-1") (CanonLaw.Ontology.EventId.mk "administration-year-1")
      true true true true false false true true true true false false false) =
  true))
    (atom_aed8023699fae23e : Prop)
    (h_atom_aed8023699fae23e : atom_aed8023699fae23e ↔ (CanonLaw.Stage7.ParishGoodsIntegration.AdministrationDutyByCanon1282
    (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.mk (CanonLaw.Ontology.PhysicalPersonId.mk "pastor-admin-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "parish-goods-1") (CanonLaw.Ontology.EventId.mk "administration-year-1")
      true true true true false false true true true true false false false) =
  true))
    (atom_5e5e7ee48894528a : Prop)
    (h_atom_5e5e7ee48894528a : atom_5e5e7ee48894528a ↔ (CanonLaw.Stage7.ParishGoodsIntegration.InitialInventoryAndOathDutiesByCanon1283
    (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.mk (CanonLaw.Ontology.PhysicalPersonId.mk "pastor-admin-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "parish-goods-1") (CanonLaw.Ontology.EventId.mk "administration-year-1")
      true true true true false false true true true true false false false) =
  true))
    (atom_5e69493dd3ce9f5f : Prop)
    (h_atom_5e69493dd3ce9f5f : atom_5e69493dd3ce9f5f ↔ (CanonLaw.Stage7.ParishGoodsIntegration.AnnualAdministrationDutiesByCanon1284
    (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.mk (CanonLaw.Ontology.PhysicalPersonId.mk "pastor-admin-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "parish-goods-1") (CanonLaw.Ontology.EventId.mk "administration-year-1")
      true true true true false false true true true true false false false) =
  true))
    (atom_5a8975281e6e1659 : Prop)
    (h_atom_5a8975281e6e1659 : atom_5a8975281e6e1659 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.AnnualAccountingDutyByCanon1287
    (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.mk (CanonLaw.Ontology.PhysicalPersonId.mk "pastor-admin-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "parish-goods-1") (CanonLaw.Ontology.EventId.mk "administration-year-1")
      true true true true false false true true true true false false false) =
  true))
    : ((atom_6cad69d991ab31d9) ∧ ((atom_aed8023699fae23e) ∧ ((atom_5e5e7ee48894528a) ∧ ((atom_5e69493dd3ce9f5f) ∧ (atom_5a8975281e6e1659))))) := by
  exact (And.intro ((h_atom_6cad69d991ab31d9.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_administrator_positive_case).1)) ((And.intro ((h_atom_aed8023699fae23e.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_administrator_positive_case).2.1)) ((And.intro ((h_atom_5e5e7ee48894528a.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_administrator_positive_case).2.2.1)) ((And.intro ((h_atom_5e69493dd3ce9f5f.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_administrator_positive_case).2.2.2.1)) ((h_atom_5a8975281e6e1659.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_administrator_positive_case).2.2.2.2)))))))))

theorem stage8_map_442c820837d1144a
    (c : CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase)
    (atom_c4f2b91b21424d53 : Prop)
    (h_atom_c4f2b91b21424d53 : atom_c4f2b91b21424d53 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.isPastor c = true))
    (atom_2a16df3436c9c14a : Prop)
    (h_atom_2a16df3436c9c14a : atom_2a16df3436c9c14a ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.entrustedParish c = true))
    (atom_0850f29a0f9f6768 : Prop)
    (h_atom_0850f29a0f9f6768 : atom_0850f29a0f9f6768 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.movableGoods c = true))
    (atom_f152a1fb19473ff8 : Prop)
    (h_atom_f152a1fb19473ff8 : atom_f152a1fb19473ff8 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.notStablePatrimony c = true))
    (atom_eb48ed1568aa75c7 : Prop)
    (h_atom_eb48ed1568aa75c7 : atom_eb48ed1568aa75c7 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.piousOrCharitablePurpose c = true))
    (atom_190f0a28f9dd6ed1 : Prop)
    (h_atom_190f0a28f9dd6ed1 : atom_190f0a28f9dd6ed1 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsDutyByCanon532 c = true))
    (atom_93dda616b8b935a9 : Prop)
    (h_atom_93dda616b8b935a9 : atom_93dda616b8b935a9 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.CharitableDonationGateByCanon1285 c = true))
    : ((atom_c4f2b91b21424d53) → ((atom_2a16df3436c9c14a) → ((atom_0850f29a0f9f6768) → ((atom_f152a1fb19473ff8) → ((atom_eb48ed1568aa75c7) → ((atom_190f0a28f9dd6ed1) ∧ (atom_93dda616b8b935a9))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4
  exact (And.intro ((h_atom_190f0a28f9dd6ed1.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_duty_composes_with_charitable_gift_conditions c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_0850f29a0f9f6768.mp h_pre_2)) ((h_atom_f152a1fb19473ff8.mp h_pre_3)) ((h_atom_eb48ed1568aa75c7.mp h_pre_4))).1)) ((h_atom_93dda616b8b935a9.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_duty_composes_with_charitable_gift_conditions c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_0850f29a0f9f6768.mp h_pre_2)) ((h_atom_f152a1fb19473ff8.mp h_pre_3)) ((h_atom_eb48ed1568aa75c7.mp h_pre_4))).2)))

theorem stage8_map_f8b2b325ab2f99e1
    (c : CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase)
    (atom_c4f2b91b21424d53 : Prop)
    (h_atom_c4f2b91b21424d53 : atom_c4f2b91b21424d53 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.isPastor c = true))
    (atom_2a16df3436c9c14a : Prop)
    (h_atom_2a16df3436c9c14a : atom_2a16df3436c9c14a ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.entrustedParish c = true))
    (atom_0850f29a0f9f6768 : Prop)
    (h_atom_0850f29a0f9f6768 : atom_0850f29a0f9f6768 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.movableGoods c = true))
    (atom_741b8375e3205e18 : Prop)
    (h_atom_741b8375e3205e18 : atom_741b8375e3205e18 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.notStablePatrimony c = false))
    (atom_eb48ed1568aa75c7 : Prop)
    (h_atom_eb48ed1568aa75c7 : atom_eb48ed1568aa75c7 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.piousOrCharitablePurpose c = true))
    (atom_190f0a28f9dd6ed1 : Prop)
    (h_atom_190f0a28f9dd6ed1 : atom_190f0a28f9dd6ed1 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsDutyByCanon532 c = true))
    (atom_5d57282236888d7f : Prop)
    (h_atom_5d57282236888d7f : atom_5d57282236888d7f ↔ (CanonLaw.Stage7.ParishGoodsIntegration.CharitableDonationGateByCanon1285 c = false))
    : ((atom_c4f2b91b21424d53) → ((atom_2a16df3436c9c14a) → ((atom_0850f29a0f9f6768) → ((atom_741b8375e3205e18) → ((atom_eb48ed1568aa75c7) → ((atom_190f0a28f9dd6ed1) ∧ (atom_5d57282236888d7f))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4
  exact (And.intro ((h_atom_190f0a28f9dd6ed1.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_duty_does_not_authorize_stable_patrimony_gift c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_0850f29a0f9f6768.mp h_pre_2)) ((h_atom_741b8375e3205e18.mp h_pre_3)) ((h_atom_eb48ed1568aa75c7.mp h_pre_4))).1)) ((h_atom_5d57282236888d7f.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.parish_duty_does_not_authorize_stable_patrimony_gift c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_0850f29a0f9f6768.mp h_pre_2)) ((h_atom_741b8375e3205e18.mp h_pre_3)) ((h_atom_eb48ed1568aa75c7.mp h_pre_4))).2)))

theorem stage8_map_6290277c71f21216
    (c : CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase)
    (atom_c4f2b91b21424d53 : Prop)
    (h_atom_c4f2b91b21424d53 : atom_c4f2b91b21424d53 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.isPastor c = true))
    (atom_2a16df3436c9c14a : Prop)
    (h_atom_2a16df3436c9c14a : atom_2a16df3436c9c14a ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.entrustedParish c = true))
    (atom_2172c73a97209cd4 : Prop)
    (h_atom_2172c73a97209cd4 : atom_2172c73a97209cd4 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.hasLegitimateAdministrationTitle c = true))
    (atom_c5b78d5fa524f028 : Prop)
    (h_atom_c5b78d5fa524f028 : atom_c5b78d5fa524f028 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.beforeBeginningFunction c = true))
    (atom_6263a98e52806749 : Prop)
    (h_atom_6263a98e52806749 : atom_6263a98e52806749 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase.notLegitimatelyExemptFromAccounting c = true))
    (atom_190f0a28f9dd6ed1 : Prop)
    (h_atom_190f0a28f9dd6ed1 : atom_190f0a28f9dd6ed1 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsDutyByCanon532 c = true))
    (atom_67e307ee948078d2 : Prop)
    (h_atom_67e307ee948078d2 : atom_67e307ee948078d2 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.AdministrationDutyByCanon1282 c = true))
    (atom_9c653875b6de5cb3 : Prop)
    (h_atom_9c653875b6de5cb3 : atom_9c653875b6de5cb3 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.InitialInventoryAndOathDutiesByCanon1283 c = true))
    (atom_65e11320e2ce91de : Prop)
    (h_atom_65e11320e2ce91de : atom_65e11320e2ce91de ↔ (CanonLaw.Stage7.ParishGoodsIntegration.AnnualAdministrationDutiesByCanon1284 c = true))
    (atom_6ad4fada27665e39 : Prop)
    (h_atom_6ad4fada27665e39 : atom_6ad4fada27665e39 ↔ (CanonLaw.Stage7.ParishGoodsIntegration.AnnualAccountingDutyByCanon1287 c = true))
    : ((atom_c4f2b91b21424d53) → ((atom_2a16df3436c9c14a) → ((atom_2172c73a97209cd4) → ((atom_c5b78d5fa524f028) → ((atom_6263a98e52806749) → ((atom_190f0a28f9dd6ed1) ∧ ((atom_67e307ee948078d2) ∧ ((atom_9c653875b6de5cb3) ∧ ((atom_65e11320e2ce91de) ∧ (atom_6ad4fada27665e39)))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4
  exact (And.intro ((h_atom_190f0a28f9dd6ed1.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.pastor_administrator_duty_set c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_2172c73a97209cd4.mp h_pre_2)) ((h_atom_c5b78d5fa524f028.mp h_pre_3)) ((h_atom_6263a98e52806749.mp h_pre_4))).1)) ((And.intro ((h_atom_67e307ee948078d2.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.pastor_administrator_duty_set c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_2172c73a97209cd4.mp h_pre_2)) ((h_atom_c5b78d5fa524f028.mp h_pre_3)) ((h_atom_6263a98e52806749.mp h_pre_4))).2.1)) ((And.intro ((h_atom_9c653875b6de5cb3.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.pastor_administrator_duty_set c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_2172c73a97209cd4.mp h_pre_2)) ((h_atom_c5b78d5fa524f028.mp h_pre_3)) ((h_atom_6263a98e52806749.mp h_pre_4))).2.2.1)) ((And.intro ((h_atom_65e11320e2ce91de.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.pastor_administrator_duty_set c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_2172c73a97209cd4.mp h_pre_2)) ((h_atom_c5b78d5fa524f028.mp h_pre_3)) ((h_atom_6263a98e52806749.mp h_pre_4))).2.2.2.1)) ((h_atom_6ad4fada27665e39.mpr (@CanonLaw.Stage7.ParishGoodsIntegration.pastor_administrator_duty_set c ((h_atom_c4f2b91b21424d53.mp h_pre_0)) ((h_atom_2a16df3436c9c14a.mp h_pre_1)) ((h_atom_2172c73a97209cd4.mp h_pre_2)) ((h_atom_c5b78d5fa524f028.mp h_pre_3)) ((h_atom_6263a98e52806749.mp h_pre_4))).2.2.2.2)))))))))

theorem stage8_map_c1f2a4f63bcfeb9a
    (c : CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase)
    (atom_a04b33c777d60cc2 : Prop)
    (h_atom_a04b33c777d60cc2 : atom_a04b33c777d60cc2 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase.isPastor c = true))
    (atom_132e06fc9b360e54 : Prop)
    (h_atom_132e06fc9b360e54 : atom_132e06fc9b360e54 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase.entrustedParish c = true))
    (atom_6301511d00307611 : Prop)
    (h_atom_6301511d00307611 : atom_6301511d00307611 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase.priest c = true))
    (atom_a1194f677741ebae : Prop)
    (h_atom_a1194f677741ebae : atom_a1194f677741ebae ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase.faithfulEntrustedToPastoralCare c = true))
    (atom_281dcac6696538da : Prop)
    (h_atom_281dcac6696538da : atom_281dcac6696538da ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.EntrustedAnointingFunctionByCanon530 c = true))
    (atom_b2c5d7eec5866eb8 : Prop)
    (h_atom_b2c5d7eec5866eb8 : atom_b2c5d7eec5866eb8 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingDutyByCanon1003 c = true))
    : ((atom_a04b33c777d60cc2) → ((atom_132e06fc9b360e54) → ((atom_6301511d00307611) → ((atom_a1194f677741ebae) → ((atom_281dcac6696538da) ∧ (atom_b2c5d7eec5866eb8)))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_281dcac6696538da.mpr (@CanonLaw.Stage7.PastoralAnointingIntegration.entrusted_pastor_function_and_pastoral_duty_coincide c ((h_atom_a04b33c777d60cc2.mp h_pre_0)) ((h_atom_132e06fc9b360e54.mp h_pre_1)) ((h_atom_6301511d00307611.mp h_pre_2)) ((h_atom_a1194f677741ebae.mp h_pre_3))).1)) ((h_atom_b2c5d7eec5866eb8.mpr (@CanonLaw.Stage7.PastoralAnointingIntegration.entrusted_pastor_function_and_pastoral_duty_coincide c ((h_atom_a04b33c777d60cc2.mp h_pre_0)) ((h_atom_132e06fc9b360e54.mp h_pre_1)) ((h_atom_6301511d00307611.mp h_pre_2)) ((h_atom_a1194f677741ebae.mp h_pre_3))).2)))

theorem stage8_map_d85a1ff32fa8bcf1
    (c : CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase)
    (atom_1b286aaf92e88409 : Prop)
    (h_atom_1b286aaf92e88409 : atom_1b286aaf92e88409 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase.isPastor c = false))
    (atom_23c0e673cc6c7619 : Prop)
    (h_atom_23c0e673cc6c7619 : atom_23c0e673cc6c7619 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase.entrustedParish c = false))
    (atom_6301511d00307611 : Prop)
    (h_atom_6301511d00307611 : atom_6301511d00307611 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase.priest c = true))
    (atom_36fb75da2a6c9851 : Prop)
    (h_atom_36fb75da2a6c9851 : atom_36fb75da2a6c9851 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase.reasonableCauseForOtherPriest c = true))
    (atom_5e76ec4ad9bd55f3 : Prop)
    (h_atom_5e76ec4ad9bd55f3 : atom_5e76ec4ad9bd55f3 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase.consentAtLeastPresumed c = true))
    (atom_e8f85903920da774 : Prop)
    (h_atom_e8f85903920da774 : atom_e8f85903920da774 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase.faithfulEntrustedToPastoralCare c = false))
    (atom_64d304bf4ee67359 : Prop)
    (h_atom_64d304bf4ee67359 : atom_64d304bf4ee67359 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.OtherPriestLiceityByCanon1003 c = true))
    (atom_6cce844be2d6d077 : Prop)
    (h_atom_6cce844be2d6d077 : atom_6cce844be2d6d077 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.EntrustedAnointingFunctionByCanon530 c = false))
    (atom_69500b1d07a9377c : Prop)
    (h_atom_69500b1d07a9377c : atom_69500b1d07a9377c ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingDutyByCanon1003 c = false))
    : ((atom_1b286aaf92e88409) → ((atom_23c0e673cc6c7619) → ((atom_6301511d00307611) → ((atom_36fb75da2a6c9851) → ((atom_5e76ec4ad9bd55f3) → ((atom_e8f85903920da774) → ((atom_64d304bf4ee67359) ∧ ((atom_6cce844be2d6d077) ∧ (atom_69500b1d07a9377c))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5
  exact (And.intro ((h_atom_64d304bf4ee67359.mpr (@CanonLaw.Stage7.PastoralAnointingIntegration.other_priest_liceity_does_not_transfer_pastor_function c ((h_atom_1b286aaf92e88409.mp h_pre_0)) ((h_atom_23c0e673cc6c7619.mp h_pre_1)) ((h_atom_6301511d00307611.mp h_pre_2)) ((h_atom_36fb75da2a6c9851.mp h_pre_3)) ((h_atom_5e76ec4ad9bd55f3.mp h_pre_4)) ((h_atom_e8f85903920da774.mp h_pre_5))).1)) ((And.intro ((h_atom_6cce844be2d6d077.mpr (@CanonLaw.Stage7.PastoralAnointingIntegration.other_priest_liceity_does_not_transfer_pastor_function c ((h_atom_1b286aaf92e88409.mp h_pre_0)) ((h_atom_23c0e673cc6c7619.mp h_pre_1)) ((h_atom_6301511d00307611.mp h_pre_2)) ((h_atom_36fb75da2a6c9851.mp h_pre_3)) ((h_atom_5e76ec4ad9bd55f3.mp h_pre_4)) ((h_atom_e8f85903920da774.mp h_pre_5))).2.1)) ((h_atom_69500b1d07a9377c.mpr (@CanonLaw.Stage7.PastoralAnointingIntegration.other_priest_liceity_does_not_transfer_pastor_function c ((h_atom_1b286aaf92e88409.mp h_pre_0)) ((h_atom_23c0e673cc6c7619.mp h_pre_1)) ((h_atom_6301511d00307611.mp h_pre_2)) ((h_atom_36fb75da2a6c9851.mp h_pre_3)) ((h_atom_5e76ec4ad9bd55f3.mp h_pre_4)) ((h_atom_e8f85903920da774.mp h_pre_5))).2.2)))))

theorem stage8_map_4265999e8d5cbc7c
    (atom_6aecea70c69ff4c4 : Prop)
    (h_atom_6aecea70c69ff4c4 : atom_6aecea70c69ff4c4 ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.EntrustedAnointingFunctionByCanon530
    (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "pastor-1") (CanonLaw.Ontology.PhysicalPersonId.mk "faithful-1")
      (CanonLaw.Ontology.EventId.mk "anointing-event-1") (CanonLaw.Ontology.JurisdictionId.mk "parish-1") true true true
      true false true) =
  true))
    (atom_f2a47613dec15faf : Prop)
    (h_atom_f2a47613dec15faf : atom_f2a47613dec15faf ↔ (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingDutyByCanon1003
    (CanonLaw.Stage7.PastoralAnointingIntegration.PastoralAnointingCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "pastor-1") (CanonLaw.Ontology.PhysicalPersonId.mk "faithful-1")
      (CanonLaw.Ontology.EventId.mk "anointing-event-1") (CanonLaw.Ontology.JurisdictionId.mk "parish-1") true true true
      true false true) =
  true))
    : ((atom_6aecea70c69ff4c4) ∧ (atom_f2a47613dec15faf)) := by
  exact (And.intro ((h_atom_6aecea70c69ff4c4.mpr (@CanonLaw.Stage7.PastoralAnointingIntegration.pastoral_anointing_positive_case).1)) ((h_atom_f2a47613dec15faf.mpr (@CanonLaw.Stage7.PastoralAnointingIntegration.pastoral_anointing_positive_case).2)))

theorem stage8_map_e1bccd47817a0d59
    (c : CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase)
    (atom_e5950c659abb879f : Prop)
    (h_atom_e5950c659abb879f : atom_e5950c659abb879f ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase.isPastor c = false))
    (atom_7844691f22580aba : Prop)
    (h_atom_7844691f22580aba : atom_7844691f22580aba ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase.isPriest c = true))
    (atom_396086e2300e6ed1 : Prop)
    (h_atom_396086e2300e6ed1 : atom_396086e2300e6ed1 ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase.dangerOfDeath c = true))
    (atom_46e58c6a05d07bd1 : Prop)
    (h_atom_46e58c6a05d07bd1 : atom_46e58c6a05d07bd1 ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.EntrustedDangerConfirmationByCanon530 c = false))
    (atom_08f42d36686a2cde : Prop)
    (h_atom_08f42d36686a2cde : atom_08f42d36686a2cde ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.ConfirmationFacultyByCanon883 c = true))
    : ((atom_e5950c659abb879f) → ((atom_7844691f22580aba) → ((atom_396086e2300e6ed1) → ((atom_46e58c6a05d07bd1) ∧ (atom_08f42d36686a2cde))))) := by
  intro h_pre_0 h_pre_1 h_pre_2
  exact (And.intro ((h_atom_46e58c6a05d07bd1.mpr (@CanonLaw.Stage7.PastoralConfirmationIntegration.death_faculty_does_not_require_entrusted_parish_function c ((h_atom_e5950c659abb879f.mp h_pre_0)) ((h_atom_7844691f22580aba.mp h_pre_1)) ((h_atom_396086e2300e6ed1.mp h_pre_2))).1)) ((h_atom_08f42d36686a2cde.mpr (@CanonLaw.Stage7.PastoralConfirmationIntegration.death_faculty_does_not_require_entrusted_parish_function c ((h_atom_e5950c659abb879f.mp h_pre_0)) ((h_atom_7844691f22580aba.mp h_pre_1)) ((h_atom_396086e2300e6ed1.mp h_pre_2))).2)))

theorem stage8_map_41456ca829501ed6
    (c : CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase)
    (atom_0fa0091037149134 : Prop)
    (h_atom_0fa0091037149134 : atom_0fa0091037149134 ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase.isPastor c = true))
    (atom_e3b845129410c7df : Prop)
    (h_atom_e3b845129410c7df : atom_e3b845129410c7df ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase.entrustedParish c = true))
    (atom_7844691f22580aba : Prop)
    (h_atom_7844691f22580aba : atom_7844691f22580aba ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase.isPriest c = true))
    (atom_396086e2300e6ed1 : Prop)
    (h_atom_396086e2300e6ed1 : atom_396086e2300e6ed1 ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase.dangerOfDeath c = true))
    (atom_49a2f5493cc96d8e : Prop)
    (h_atom_49a2f5493cc96d8e : atom_49a2f5493cc96d8e ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.EntrustedDangerConfirmationByCanon530 c = true))
    (atom_08f42d36686a2cde : Prop)
    (h_atom_08f42d36686a2cde : atom_08f42d36686a2cde ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.ConfirmationFacultyByCanon883 c = true))
    : ((atom_0fa0091037149134) → ((atom_e3b845129410c7df) → ((atom_7844691f22580aba) → ((atom_396086e2300e6ed1) → ((atom_49a2f5493cc96d8e) ∧ (atom_08f42d36686a2cde)))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_49a2f5493cc96d8e.mpr (@CanonLaw.Stage7.PastoralConfirmationIntegration.entrusted_pastor_and_death_faculty_coincide_in_case c ((h_atom_0fa0091037149134.mp h_pre_0)) ((h_atom_e3b845129410c7df.mp h_pre_1)) ((h_atom_7844691f22580aba.mp h_pre_2)) ((h_atom_396086e2300e6ed1.mp h_pre_3))).1)) ((h_atom_08f42d36686a2cde.mpr (@CanonLaw.Stage7.PastoralConfirmationIntegration.entrusted_pastor_and_death_faculty_coincide_in_case c ((h_atom_0fa0091037149134.mp h_pre_0)) ((h_atom_e3b845129410c7df.mp h_pre_1)) ((h_atom_7844691f22580aba.mp h_pre_2)) ((h_atom_396086e2300e6ed1.mp h_pre_3))).2)))

theorem stage8_map_4e667c984037d041
    (atom_99f3520a31a6c980 : Prop)
    (h_atom_99f3520a31a6c980 : atom_99f3520a31a6c980 ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.EntrustedDangerConfirmationByCanon530
    (CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "pastor-1") (CanonLaw.Ontology.JuridicPersonId.mk "parish-1")
      (CanonLaw.Ontology.EventId.mk "confirmation-danger-1") true true true true) =
  true))
    (atom_ccbe41ab3faf2158 : Prop)
    (h_atom_ccbe41ab3faf2158 : atom_ccbe41ab3faf2158 ↔ (CanonLaw.Stage7.PastoralConfirmationIntegration.ConfirmationFacultyByCanon883
    (CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "pastor-1") (CanonLaw.Ontology.JuridicPersonId.mk "parish-1")
      (CanonLaw.Ontology.EventId.mk "confirmation-danger-1") true true true true) =
  true))
    : ((atom_99f3520a31a6c980) ∧ (atom_ccbe41ab3faf2158)) := by
  exact (And.intro ((h_atom_99f3520a31a6c980.mpr (@CanonLaw.Stage7.PastoralConfirmationIntegration.pastor_confirmation_positive_case).1)) ((h_atom_ccbe41ab3faf2158.mpr (@CanonLaw.Stage7.PastoralConfirmationIntegration.pastor_confirmation_positive_case).2)))

theorem stage8_map_ba2733b07075b513
    (m : CanonLaw.Stage7.PenalIntegration.PenalMatter)
    (atom_9c3d8a4f4907526f : Prop)
    (h_atom_9c3d8a4f4907526f : atom_9c3d8a4f4907526f ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1720Offender m =
  CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1342Offender m))
    (atom_74c765e72287761e : Prop)
    (h_atom_74c765e72287761e : atom_74c765e72287761e ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1720Offense m =
  CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1342Delict m))
    (atom_99bed52160d96e8e : Prop)
    (h_atom_99bed52160d96e8e : atom_99bed52160d96e8e ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.justReasonsAgainstTrial m = true))
    (atom_35300ead84006b8f : Prop)
    (h_atom_35300ead84006b8f : atom_35300ead84006b8f ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.defenseObserved m = true))
    (atom_5ef2b4a8f9f1bad1 : Prop)
    (h_atom_5ef2b4a8f9f1bad1 : atom_5ef2b4a8f9f1bad1 ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.moralCertainty m = true))
    (atom_32076d2741a8e953 : Prop)
    (h_atom_32076d2741a8e953 : atom_32076d2741a8e953 ↔ (CanonLaw.Stage7.PenalIntegration.Canon1720DecreeProcedureReady m = true))
    (atom_2e744900f1b38dd9 : Prop)
    (h_atom_2e744900f1b38dd9 : atom_2e744900f1b38dd9 ↔ (CanonLaw.Stage7.PenalIntegration.Canon1342NecessaryDecreeGate m = true))
    : ((atom_9c3d8a4f4907526f) → ((atom_74c765e72287761e) → ((atom_99bed52160d96e8e) → ((atom_35300ead84006b8f) → ((atom_5ef2b4a8f9f1bad1) → ((atom_32076d2741a8e953) → ((atom_9c3d8a4f4907526f) ∧ ((atom_74c765e72287761e) ∧ (atom_2e744900f1b38dd9))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5
  exact (And.intro ((h_atom_9c3d8a4f4907526f.mpr (@CanonLaw.Stage7.PenalIntegration.c1720_procedure_supplies_c1342_procedure_premise m ((h_atom_9c3d8a4f4907526f.mp h_pre_0)) ((h_atom_74c765e72287761e.mp h_pre_1)) ((h_atom_99bed52160d96e8e.mp h_pre_2)) ((h_atom_35300ead84006b8f.mp h_pre_3)) ((h_atom_5ef2b4a8f9f1bad1.mp h_pre_4)) ((h_atom_32076d2741a8e953.mp h_pre_5))).1)) ((And.intro ((h_atom_74c765e72287761e.mpr (@CanonLaw.Stage7.PenalIntegration.c1720_procedure_supplies_c1342_procedure_premise m ((h_atom_9c3d8a4f4907526f.mp h_pre_0)) ((h_atom_74c765e72287761e.mp h_pre_1)) ((h_atom_99bed52160d96e8e.mp h_pre_2)) ((h_atom_35300ead84006b8f.mp h_pre_3)) ((h_atom_5ef2b4a8f9f1bad1.mp h_pre_4)) ((h_atom_32076d2741a8e953.mp h_pre_5))).2.1)) ((h_atom_2e744900f1b38dd9.mpr (@CanonLaw.Stage7.PenalIntegration.c1720_procedure_supplies_c1342_procedure_premise m ((h_atom_9c3d8a4f4907526f.mp h_pre_0)) ((h_atom_74c765e72287761e.mp h_pre_1)) ((h_atom_99bed52160d96e8e.mp h_pre_2)) ((h_atom_35300ead84006b8f.mp h_pre_3)) ((h_atom_5ef2b4a8f9f1bad1.mp h_pre_4)) ((h_atom_32076d2741a8e953.mp h_pre_5))).2.2)))))

theorem stage8_map_f503e2dbb57658a5
    (m : CanonLaw.Stage7.PenalIntegration.PenalMatter)
    (atom_9c3d8a4f4907526f : Prop)
    (h_atom_9c3d8a4f4907526f : atom_9c3d8a4f4907526f ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1720Offender m =
  CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1342Offender m))
    (atom_74c765e72287761e : Prop)
    (h_atom_74c765e72287761e : atom_74c765e72287761e ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1720Offense m =
  CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1342Delict m))
    (atom_9fb73493c4b38598 : Prop)
    (h_atom_9fb73493c4b38598 : atom_9fb73493c4b38598 ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.justReasonsAgainstTrial m = false))
    (atom_35300ead84006b8f : Prop)
    (h_atom_35300ead84006b8f : atom_35300ead84006b8f ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.defenseObserved m = true))
    (atom_5ef2b4a8f9f1bad1 : Prop)
    (h_atom_5ef2b4a8f9f1bad1 : atom_5ef2b4a8f9f1bad1 ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.moralCertainty m = true))
    (atom_32076d2741a8e953 : Prop)
    (h_atom_32076d2741a8e953 : atom_32076d2741a8e953 ↔ (CanonLaw.Stage7.PenalIntegration.Canon1720DecreeProcedureReady m = true))
    (atom_68e5999df351265a : Prop)
    (h_atom_68e5999df351265a : atom_68e5999df351265a ↔ (CanonLaw.Stage7.PenalIntegration.Canon1342NecessaryDecreeGate m = false))
    : ((atom_9c3d8a4f4907526f) → ((atom_74c765e72287761e) → ((atom_9fb73493c4b38598) → ((atom_35300ead84006b8f) → ((atom_5ef2b4a8f9f1bad1) → ((atom_32076d2741a8e953) → ((atom_9c3d8a4f4907526f) ∧ ((atom_74c765e72287761e) ∧ ((atom_32076d2741a8e953) ∧ (atom_68e5999df351265a)))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5
  exact (And.intro ((h_atom_9c3d8a4f4907526f.mpr (@CanonLaw.Stage7.PenalIntegration.c1720_ready_without_just_reasons_fails_c1342_gate m ((h_atom_9c3d8a4f4907526f.mp h_pre_0)) ((h_atom_74c765e72287761e.mp h_pre_1)) ((h_atom_9fb73493c4b38598.mp h_pre_2)) ((h_atom_35300ead84006b8f.mp h_pre_3)) ((h_atom_5ef2b4a8f9f1bad1.mp h_pre_4)) ((h_atom_32076d2741a8e953.mp h_pre_5))).1)) ((And.intro ((h_atom_74c765e72287761e.mpr (@CanonLaw.Stage7.PenalIntegration.c1720_ready_without_just_reasons_fails_c1342_gate m ((h_atom_9c3d8a4f4907526f.mp h_pre_0)) ((h_atom_74c765e72287761e.mp h_pre_1)) ((h_atom_9fb73493c4b38598.mp h_pre_2)) ((h_atom_35300ead84006b8f.mp h_pre_3)) ((h_atom_5ef2b4a8f9f1bad1.mp h_pre_4)) ((h_atom_32076d2741a8e953.mp h_pre_5))).2.1)) ((And.intro ((h_atom_32076d2741a8e953.mpr (@CanonLaw.Stage7.PenalIntegration.c1720_ready_without_just_reasons_fails_c1342_gate m ((h_atom_9c3d8a4f4907526f.mp h_pre_0)) ((h_atom_74c765e72287761e.mp h_pre_1)) ((h_atom_9fb73493c4b38598.mp h_pre_2)) ((h_atom_35300ead84006b8f.mp h_pre_3)) ((h_atom_5ef2b4a8f9f1bad1.mp h_pre_4)) ((h_atom_32076d2741a8e953.mp h_pre_5))).2.2.1)) ((h_atom_68e5999df351265a.mpr (@CanonLaw.Stage7.PenalIntegration.c1720_ready_without_just_reasons_fails_c1342_gate m ((h_atom_9c3d8a4f4907526f.mp h_pre_0)) ((h_atom_74c765e72287761e.mp h_pre_1)) ((h_atom_9fb73493c4b38598.mp h_pre_2)) ((h_atom_35300ead84006b8f.mp h_pre_3)) ((h_atom_5ef2b4a8f9f1bad1.mp h_pre_4)) ((h_atom_32076d2741a8e953.mp h_pre_5))).2.2.2)))))))

theorem stage8_map_f9606dc1b8e047ae
    (m : CanonLaw.Stage7.PenalIntegration.PenalMatter)
    (atom_ccbfe355e5e5d3d8 : Prop)
    (h_atom_ccbfe355e5e5d3d8 : atom_ccbfe355e5e5d3d8 ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1720Offender m =
  CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1321Offender m))
    (atom_289e5e1e2e5ed770 : Prop)
    (h_atom_289e5e1e2e5ed770 : atom_289e5e1e2e5ed770 ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1720Offense m =
  CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1321Delict m))
    (atom_32076d2741a8e953 : Prop)
    (h_atom_32076d2741a8e953 : atom_32076d2741a8e953 ↔ (CanonLaw.Stage7.PenalIntegration.Canon1720DecreeProcedureReady m = true))
    (atom_94c39ed8ea627d0b : Prop)
    (h_atom_94c39ed8ea627d0b : atom_94c39ed8ea627d0b ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.externalViolation m = true))
    : ((atom_ccbfe355e5e5d3d8) → ((atom_289e5e1e2e5ed770) → ((atom_32076d2741a8e953) → ((atom_ccbfe355e5e5d3d8) ∧ ((atom_289e5e1e2e5ed770) ∧ (atom_94c39ed8ea627d0b)))))) := by
  intro h_pre_0 h_pre_1 h_pre_2
  exact (And.intro ((h_atom_ccbfe355e5e5d3d8.mpr (@CanonLaw.Stage7.PenalIntegration.decree_procedure_readiness_requires_external_violation m ((h_atom_ccbfe355e5e5d3d8.mp h_pre_0)) ((h_atom_289e5e1e2e5ed770.mp h_pre_1)) ((h_atom_32076d2741a8e953.mp h_pre_2))).1)) ((And.intro ((h_atom_289e5e1e2e5ed770.mpr (@CanonLaw.Stage7.PenalIntegration.decree_procedure_readiness_requires_external_violation m ((h_atom_ccbfe355e5e5d3d8.mp h_pre_0)) ((h_atom_289e5e1e2e5ed770.mp h_pre_1)) ((h_atom_32076d2741a8e953.mp h_pre_2))).2.1)) ((h_atom_94c39ed8ea627d0b.mpr (@CanonLaw.Stage7.PenalIntegration.decree_procedure_readiness_requires_external_violation m ((h_atom_ccbfe355e5e5d3d8.mp h_pre_0)) ((h_atom_289e5e1e2e5ed770.mp h_pre_1)) ((h_atom_32076d2741a8e953.mp h_pre_2))).2.2)))))

theorem stage8_map_1828979bfadb73dc
    (m : CanonLaw.Stage7.PenalIntegration.PenalMatter)
    (atom_aea555de08b76983 : Prop)
    (h_atom_aea555de08b76983 : atom_aea555de08b76983 ↔ (CanonLaw.Stage7.PenalIntegration.Canon1321NecessaryThreshold m = true))
    (atom_349201004542c6eb : Prop)
    (h_atom_349201004542c6eb : atom_349201004542c6eb ↔ (CanonLaw.Stage7.PenalIntegration.Canon1324Mitigated m = true))
    (atom_dc9e63934f5302a4 : Prop)
    (h_atom_dc9e63934f5302a4 : atom_dc9e63934f5302a4 ↔ (CanonLaw.Stage7.PenalIntegration.AutomaticPenaltyScreen m = false))
    : ((atom_aea555de08b76983) → ((atom_349201004542c6eb) → (atom_dc9e63934f5302a4))) := by
  intro h_pre_0 h_pre_1
  exact (h_atom_dc9e63934f5302a4.mpr (@CanonLaw.Stage7.PenalIntegration.mitigation_blocks_automatic_route m ((h_atom_aea555de08b76983.mp h_pre_0)) ((h_atom_349201004542c6eb.mp h_pre_1))))

theorem stage8_map_7780fc7b476ecf19
    (m : CanonLaw.Stage7.PenalIntegration.PenalMatter)
    (atom_ccbfe355e5e5d3d8 : Prop)
    (h_atom_ccbfe355e5e5d3d8 : atom_ccbfe355e5e5d3d8 ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1720Offender m =
  CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1321Offender m))
    (atom_289e5e1e2e5ed770 : Prop)
    (h_atom_289e5e1e2e5ed770 : atom_289e5e1e2e5ed770 ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1720Offense m =
  CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1321Delict m))
    (atom_32076d2741a8e953 : Prop)
    (h_atom_32076d2741a8e953 : atom_32076d2741a8e953 ↔ (CanonLaw.Stage7.PenalIntegration.Canon1720DecreeProcedureReady m = true))
    (atom_430b069229fb34f3 : Prop)
    (h_atom_430b069229fb34f3 : atom_430b069229fb34f3 ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.graveImputability m = false))
    (atom_7b0ee275470eafc7 : Prop)
    (h_atom_7b0ee275470eafc7 : atom_7b0ee275470eafc7 ↔ (CanonLaw.Stage7.PenalIntegration.Canon1321NecessaryThreshold m = false))
    : ((atom_ccbfe355e5e5d3d8) → ((atom_289e5e1e2e5ed770) → ((atom_32076d2741a8e953) → ((atom_430b069229fb34f3) → ((atom_ccbfe355e5e5d3d8) ∧ ((atom_289e5e1e2e5ed770) ∧ ((atom_32076d2741a8e953) ∧ (atom_7b0ee275470eafc7)))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (And.intro ((h_atom_ccbfe355e5e5d3d8.mpr (@CanonLaw.Stage7.PenalIntegration.procedure_ready_does_not_establish_grave_imputability m ((h_atom_ccbfe355e5e5d3d8.mp h_pre_0)) ((h_atom_289e5e1e2e5ed770.mp h_pre_1)) ((h_atom_32076d2741a8e953.mp h_pre_2)) ((h_atom_430b069229fb34f3.mp h_pre_3))).1)) ((And.intro ((h_atom_289e5e1e2e5ed770.mpr (@CanonLaw.Stage7.PenalIntegration.procedure_ready_does_not_establish_grave_imputability m ((h_atom_ccbfe355e5e5d3d8.mp h_pre_0)) ((h_atom_289e5e1e2e5ed770.mp h_pre_1)) ((h_atom_32076d2741a8e953.mp h_pre_2)) ((h_atom_430b069229fb34f3.mp h_pre_3))).2.1)) ((And.intro ((h_atom_32076d2741a8e953.mpr (@CanonLaw.Stage7.PenalIntegration.procedure_ready_does_not_establish_grave_imputability m ((h_atom_ccbfe355e5e5d3d8.mp h_pre_0)) ((h_atom_289e5e1e2e5ed770.mp h_pre_1)) ((h_atom_32076d2741a8e953.mp h_pre_2)) ((h_atom_430b069229fb34f3.mp h_pre_3))).2.2.1)) ((h_atom_7b0ee275470eafc7.mpr (@CanonLaw.Stage7.PenalIntegration.procedure_ready_does_not_establish_grave_imputability m ((h_atom_ccbfe355e5e5d3d8.mp h_pre_0)) ((h_atom_289e5e1e2e5ed770.mp h_pre_1)) ((h_atom_32076d2741a8e953.mp h_pre_2)) ((h_atom_430b069229fb34f3.mp h_pre_3))).2.2.2)))))))

theorem stage8_map_adb13dfca6a255db
    (atom_d41d8f15acbd898a : Prop)
    (h_atom_d41d8f15acbd898a : atom_d41d8f15acbd898a ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1720Offender
    (CanonLaw.Stage7.PenalIntegration.PenalMatter.mk (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1") (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") (CanonLaw.Ontology.EventId.mk "offense-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") 30 true false true false false true false true true true true true
      false true true fun x => rfl) =
  CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1321Offender
    (CanonLaw.Stage7.PenalIntegration.PenalMatter.mk (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1") (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") (CanonLaw.Ontology.EventId.mk "offense-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") 30 true false true false false true false true true true true true
      false true true fun x => rfl)))
    (atom_51d563eb4adcb7fe : Prop)
    (h_atom_51d563eb4adcb7fe : atom_51d563eb4adcb7fe ↔ (CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1720Offense
    (CanonLaw.Stage7.PenalIntegration.PenalMatter.mk (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1") (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") (CanonLaw.Ontology.EventId.mk "offense-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") 30 true false true false false true false true true true true true
      false true true fun x => rfl) =
  CanonLaw.Stage7.PenalIntegration.PenalMatter.canon1321Delict
    (CanonLaw.Stage7.PenalIntegration.PenalMatter.mk (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1") (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") (CanonLaw.Ontology.EventId.mk "offense-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") 30 true false true false false true false true true true true true
      false true true fun x => rfl)))
    (atom_c22dfab6844b3134 : Prop)
    (h_atom_c22dfab6844b3134 : atom_c22dfab6844b3134 ↔ (CanonLaw.Stage7.PenalIntegration.Canon1720DecreeProcedureReady
    (CanonLaw.Stage7.PenalIntegration.PenalMatter.mk (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1") (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") (CanonLaw.Ontology.EventId.mk "offense-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") 30 true false true false false true false true true true true true
      false true true fun x => rfl) =
  true))
    (atom_ec1c3359d077e606 : Prop)
    (h_atom_ec1c3359d077e606 : atom_ec1c3359d077e606 ↔ (CanonLaw.Stage7.PenalIntegration.Canon1321NecessaryThreshold
    (CanonLaw.Stage7.PenalIntegration.PenalMatter.mk (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1") (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") (CanonLaw.Ontology.EventId.mk "offense-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") 30 true false true false false true false true true true true true
      false true true fun x => rfl) =
  false))
    (atom_713993032c8fb846 : Prop)
    (h_atom_713993032c8fb846 : atom_713993032c8fb846 ↔ (CanonLaw.Stage7.PenalIntegration.AutomaticPenaltyScreen
    (CanonLaw.Stage7.PenalIntegration.PenalMatter.mk (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1") (CanonLaw.Ontology.PhysicalPersonId.mk "offender-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") (CanonLaw.Ontology.EventId.mk "offense-1")
      (CanonLaw.Ontology.EventId.mk "offense-1") 30 true false true false false true false true true true true true
      false true true fun x => rfl) =
  false))
    : ((atom_d41d8f15acbd898a) ∧ ((atom_51d563eb4adcb7fe) ∧ ((atom_c22dfab6844b3134) ∧ ((atom_ec1c3359d077e606) ∧ (atom_713993032c8fb846))))) := by
  exact (And.intro ((h_atom_d41d8f15acbd898a.mpr (@CanonLaw.Stage7.PenalIntegration.same_matter_procedure_without_liability_threshold).1)) ((And.intro ((h_atom_51d563eb4adcb7fe.mpr (@CanonLaw.Stage7.PenalIntegration.same_matter_procedure_without_liability_threshold).2.1)) ((And.intro ((h_atom_c22dfab6844b3134.mpr (@CanonLaw.Stage7.PenalIntegration.same_matter_procedure_without_liability_threshold).2.2.1)) ((And.intro ((h_atom_ec1c3359d077e606.mpr (@CanonLaw.Stage7.PenalIntegration.same_matter_procedure_without_liability_threshold).2.2.2.1)) ((h_atom_713993032c8fb846.mpr (@CanonLaw.Stage7.PenalIntegration.same_matter_procedure_without_liability_threshold).2.2.2.2)))))))))

theorem stage8_map_9c8d9bf7e0bd1434
    (c : CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase)
    (atom_505a1c597d6b2eac : Prop)
    (h_atom_505a1c597d6b2eac : atom_505a1c597d6b2eac ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.canon325Ordinary c =
  CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.canon1301Ordinary c))
    (atom_680f76c1c1f06572 : Prop)
    (h_atom_680f76c1c1f06572 : atom_680f76c1c1f06572 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.canon325DonationOrLegacy c =
  CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.canon1301Disposition c))
    (atom_5d34840be593d337 : Prop)
    (h_atom_5d34840be593d337 : atom_5d34840be593d337 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.privateAssociation c = true))
    (atom_2a9d05e8496dfdb8 : Prop)
    (h_atom_2a9d05e8496dfdb8 : atom_2a9d05e8496dfdb8 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.piousDonationOrLegacy c = true))
    (atom_a126130acf8418b5 : Prop)
    (h_atom_a126130acf8418b5 : atom_a126130acf8418b5 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.ordinaryCompetent c = true))
    (atom_b768d4ed66ee36bf : Prop)
    (h_atom_b768d4ed66ee36bf : atom_b768d4ed66ee36bf ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.piousDisposition c = true))
    (atom_85fe2048e854fba3 : Prop)
    (h_atom_85fe2048e854fba3 : atom_85fe2048e854fba3 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.contraryStipulationToExecutorRight c = true))
    (atom_9615ace27af03c6e : Prop)
    (h_atom_9615ace27af03c6e : atom_9615ace27af03c6e ↔ (CanonLaw.Stage7.PiousGoodsIntegration.OversightByCanon325 c = true))
    (atom_de0ae54c7756ec68 : Prop)
    (h_atom_de0ae54c7756ec68 : atom_de0ae54c7756ec68 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.ExecutorCompetenceByCanon1301 c = true))
    (atom_80ffc4a90a5b7370 : Prop)
    (h_atom_80ffc4a90a5b7370 : atom_80ffc4a90a5b7370 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.ContraryExecutorClauseEffectByCanon1301 c = true))
    : ((atom_505a1c597d6b2eac) → ((atom_680f76c1c1f06572) → ((atom_5d34840be593d337) → ((atom_2a9d05e8496dfdb8) → ((atom_a126130acf8418b5) → ((atom_b768d4ed66ee36bf) → ((atom_85fe2048e854fba3) → ((atom_505a1c597d6b2eac) ∧ ((atom_680f76c1c1f06572) ∧ ((atom_9615ace27af03c6e) ∧ ((atom_de0ae54c7756ec68) ∧ (atom_80ffc4a90a5b7370)))))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5 h_pre_6
  exact (And.intro ((h_atom_505a1c597d6b2eac.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.contrary_clause_does_not_remove_oversight_or_executor_competence c ((h_atom_505a1c597d6b2eac.mp h_pre_0)) ((h_atom_680f76c1c1f06572.mp h_pre_1)) ((h_atom_5d34840be593d337.mp h_pre_2)) ((h_atom_2a9d05e8496dfdb8.mp h_pre_3)) ((h_atom_a126130acf8418b5.mp h_pre_4)) ((h_atom_b768d4ed66ee36bf.mp h_pre_5)) ((h_atom_85fe2048e854fba3.mp h_pre_6))).1)) ((And.intro ((h_atom_680f76c1c1f06572.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.contrary_clause_does_not_remove_oversight_or_executor_competence c ((h_atom_505a1c597d6b2eac.mp h_pre_0)) ((h_atom_680f76c1c1f06572.mp h_pre_1)) ((h_atom_5d34840be593d337.mp h_pre_2)) ((h_atom_2a9d05e8496dfdb8.mp h_pre_3)) ((h_atom_a126130acf8418b5.mp h_pre_4)) ((h_atom_b768d4ed66ee36bf.mp h_pre_5)) ((h_atom_85fe2048e854fba3.mp h_pre_6))).2.1)) ((And.intro ((h_atom_9615ace27af03c6e.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.contrary_clause_does_not_remove_oversight_or_executor_competence c ((h_atom_505a1c597d6b2eac.mp h_pre_0)) ((h_atom_680f76c1c1f06572.mp h_pre_1)) ((h_atom_5d34840be593d337.mp h_pre_2)) ((h_atom_2a9d05e8496dfdb8.mp h_pre_3)) ((h_atom_a126130acf8418b5.mp h_pre_4)) ((h_atom_b768d4ed66ee36bf.mp h_pre_5)) ((h_atom_85fe2048e854fba3.mp h_pre_6))).2.2.1)) ((And.intro ((h_atom_de0ae54c7756ec68.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.contrary_clause_does_not_remove_oversight_or_executor_competence c ((h_atom_505a1c597d6b2eac.mp h_pre_0)) ((h_atom_680f76c1c1f06572.mp h_pre_1)) ((h_atom_5d34840be593d337.mp h_pre_2)) ((h_atom_2a9d05e8496dfdb8.mp h_pre_3)) ((h_atom_a126130acf8418b5.mp h_pre_4)) ((h_atom_b768d4ed66ee36bf.mp h_pre_5)) ((h_atom_85fe2048e854fba3.mp h_pre_6))).2.2.2.1)) ((h_atom_80ffc4a90a5b7370.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.contrary_clause_does_not_remove_oversight_or_executor_competence c ((h_atom_505a1c597d6b2eac.mp h_pre_0)) ((h_atom_680f76c1c1f06572.mp h_pre_1)) ((h_atom_5d34840be593d337.mp h_pre_2)) ((h_atom_2a9d05e8496dfdb8.mp h_pre_3)) ((h_atom_a126130acf8418b5.mp h_pre_4)) ((h_atom_b768d4ed66ee36bf.mp h_pre_5)) ((h_atom_85fe2048e854fba3.mp h_pre_6))).2.2.2.2)))))))))

theorem stage8_map_1ef212b467d31ebb
    (c : CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase)
    (atom_505a1c597d6b2eac : Prop)
    (h_atom_505a1c597d6b2eac : atom_505a1c597d6b2eac ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.canon325Ordinary c =
  CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.canon1301Ordinary c))
    (atom_680f76c1c1f06572 : Prop)
    (h_atom_680f76c1c1f06572 : atom_680f76c1c1f06572 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.canon325DonationOrLegacy c =
  CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.canon1301Disposition c))
    (atom_5d34840be593d337 : Prop)
    (h_atom_5d34840be593d337 : atom_5d34840be593d337 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.privateAssociation c = true))
    (atom_2a9d05e8496dfdb8 : Prop)
    (h_atom_2a9d05e8496dfdb8 : atom_2a9d05e8496dfdb8 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.piousDonationOrLegacy c = true))
    (atom_a126130acf8418b5 : Prop)
    (h_atom_a126130acf8418b5 : atom_a126130acf8418b5 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.ordinaryCompetent c = true))
    (atom_b768d4ed66ee36bf : Prop)
    (h_atom_b768d4ed66ee36bf : atom_b768d4ed66ee36bf ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.piousDisposition c = true))
    (atom_9615ace27af03c6e : Prop)
    (h_atom_9615ace27af03c6e : atom_9615ace27af03c6e ↔ (CanonLaw.Stage7.PiousGoodsIntegration.OversightByCanon325 c = true))
    (atom_de0ae54c7756ec68 : Prop)
    (h_atom_de0ae54c7756ec68 : atom_de0ae54c7756ec68 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.ExecutorCompetenceByCanon1301 c = true))
    (atom_5902b876d75f0cd7 : Prop)
    (h_atom_5902b876d75f0cd7 : atom_5902b876d75f0cd7 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.ExecutionOversightByCanon1301 c = true))
    : ((atom_505a1c597d6b2eac) → ((atom_680f76c1c1f06572) → ((atom_5d34840be593d337) → ((atom_2a9d05e8496dfdb8) → ((atom_a126130acf8418b5) → ((atom_b768d4ed66ee36bf) → ((atom_505a1c597d6b2eac) ∧ ((atom_680f76c1c1f06572) ∧ ((atom_9615ace27af03c6e) ∧ ((atom_de0ae54c7756ec68) ∧ (atom_5902b876d75f0cd7))))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5
  exact (And.intro ((h_atom_505a1c597d6b2eac.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.pious_donation_oversight_and_execution_route c ((h_atom_505a1c597d6b2eac.mp h_pre_0)) ((h_atom_680f76c1c1f06572.mp h_pre_1)) ((h_atom_5d34840be593d337.mp h_pre_2)) ((h_atom_2a9d05e8496dfdb8.mp h_pre_3)) ((h_atom_a126130acf8418b5.mp h_pre_4)) ((h_atom_b768d4ed66ee36bf.mp h_pre_5))).1)) ((And.intro ((h_atom_680f76c1c1f06572.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.pious_donation_oversight_and_execution_route c ((h_atom_505a1c597d6b2eac.mp h_pre_0)) ((h_atom_680f76c1c1f06572.mp h_pre_1)) ((h_atom_5d34840be593d337.mp h_pre_2)) ((h_atom_2a9d05e8496dfdb8.mp h_pre_3)) ((h_atom_a126130acf8418b5.mp h_pre_4)) ((h_atom_b768d4ed66ee36bf.mp h_pre_5))).2.1)) ((And.intro ((h_atom_9615ace27af03c6e.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.pious_donation_oversight_and_execution_route c ((h_atom_505a1c597d6b2eac.mp h_pre_0)) ((h_atom_680f76c1c1f06572.mp h_pre_1)) ((h_atom_5d34840be593d337.mp h_pre_2)) ((h_atom_2a9d05e8496dfdb8.mp h_pre_3)) ((h_atom_a126130acf8418b5.mp h_pre_4)) ((h_atom_b768d4ed66ee36bf.mp h_pre_5))).2.2.1)) ((And.intro ((h_atom_de0ae54c7756ec68.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.pious_donation_oversight_and_execution_route c ((h_atom_505a1c597d6b2eac.mp h_pre_0)) ((h_atom_680f76c1c1f06572.mp h_pre_1)) ((h_atom_5d34840be593d337.mp h_pre_2)) ((h_atom_2a9d05e8496dfdb8.mp h_pre_3)) ((h_atom_a126130acf8418b5.mp h_pre_4)) ((h_atom_b768d4ed66ee36bf.mp h_pre_5))).2.2.2.1)) ((h_atom_5902b876d75f0cd7.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.pious_donation_oversight_and_execution_route c ((h_atom_505a1c597d6b2eac.mp h_pre_0)) ((h_atom_680f76c1c1f06572.mp h_pre_1)) ((h_atom_5d34840be593d337.mp h_pre_2)) ((h_atom_2a9d05e8496dfdb8.mp h_pre_3)) ((h_atom_a126130acf8418b5.mp h_pre_4)) ((h_atom_b768d4ed66ee36bf.mp h_pre_5))).2.2.2.2)))))))))

theorem stage8_map_a760845c7f28259e
    (atom_56d7ab82f444695c : Prop)
    (h_atom_56d7ab82f444695c : atom_56d7ab82f444695c ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.canon325Ordinary
    (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.mk (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "private-association-1") (CanonLaw.Ontology.EventId.mk "pious-legacy-1")
      (CanonLaw.Ontology.EventId.mk "pious-legacy-1") true true true true false) =
  CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.canon1301Ordinary
    (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.mk (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "private-association-1") (CanonLaw.Ontology.EventId.mk "pious-legacy-1")
      (CanonLaw.Ontology.EventId.mk "pious-legacy-1") true true true true false)))
    (atom_adc5ed0924167296 : Prop)
    (h_atom_adc5ed0924167296 : atom_adc5ed0924167296 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.canon325DonationOrLegacy
    (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.mk (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "private-association-1") (CanonLaw.Ontology.EventId.mk "pious-legacy-1")
      (CanonLaw.Ontology.EventId.mk "pious-legacy-1") true true true true false) =
  CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.canon1301Disposition
    (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.mk (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "private-association-1") (CanonLaw.Ontology.EventId.mk "pious-legacy-1")
      (CanonLaw.Ontology.EventId.mk "pious-legacy-1") true true true true false)))
    (atom_797f23cf92ebe407 : Prop)
    (h_atom_797f23cf92ebe407 : atom_797f23cf92ebe407 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.OversightByCanon325
    (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.mk (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "private-association-1") (CanonLaw.Ontology.EventId.mk "pious-legacy-1")
      (CanonLaw.Ontology.EventId.mk "pious-legacy-1") true true true true false) =
  true))
    (atom_1c41a92ad2d59415 : Prop)
    (h_atom_1c41a92ad2d59415 : atom_1c41a92ad2d59415 ↔ (CanonLaw.Stage7.PiousGoodsIntegration.ExecutorCompetenceByCanon1301
    (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.mk (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "private-association-1") (CanonLaw.Ontology.EventId.mk "pious-legacy-1")
      (CanonLaw.Ontology.EventId.mk "pious-legacy-1") true true true true false) =
  true))
    (atom_5e0556130292c47a : Prop)
    (h_atom_5e0556130292c47a : atom_5e0556130292c47a ↔ (CanonLaw.Stage7.PiousGoodsIntegration.ExecutionOversightByCanon1301
    (CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase.mk (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "local-ordinary-1")
      (CanonLaw.Ontology.JuridicPersonId.mk "private-association-1") (CanonLaw.Ontology.EventId.mk "pious-legacy-1")
      (CanonLaw.Ontology.EventId.mk "pious-legacy-1") true true true true false) =
  true))
    : ((atom_56d7ab82f444695c) ∧ ((atom_adc5ed0924167296) ∧ ((atom_797f23cf92ebe407) ∧ ((atom_1c41a92ad2d59415) ∧ (atom_5e0556130292c47a))))) := by
  exact (And.intro ((h_atom_56d7ab82f444695c.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.pious_legacy_positive_case).1)) ((And.intro ((h_atom_adc5ed0924167296.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.pious_legacy_positive_case).2.1)) ((And.intro ((h_atom_797f23cf92ebe407.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.pious_legacy_positive_case).2.2.1)) ((And.intro ((h_atom_1c41a92ad2d59415.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.pious_legacy_positive_case).2.2.2.1)) ((h_atom_5e0556130292c47a.mpr (@CanonLaw.Stage7.PiousGoodsIntegration.pious_legacy_positive_case).2.2.2.2)))))))))

theorem stage8_map_449e2fd80ede922e
    (p : CanonLaw.Stage7.SacramentalProcedure.PersonBaptismCase)
    (atom_b661cd361b5f8080 : Prop)
    (h_atom_b661cd361b5f8080 : atom_b661cd361b5f8080 ↔ (CanonLaw.Stage7.SacramentalProcedure.PersonBaptismCase.baptized p = false))
    (atom_bb140a03707d5134 : Prop)
    (h_atom_bb140a03707d5134 : atom_bb140a03707d5134 ↔ (CanonLaw.Stage7.SacramentalProcedure.PersonBaptismCase.proceduralStatus p =
  CanonLaw.BookVII.ProceduralRules.BaptismalStatus.baptized))
    : ((atom_b661cd361b5f8080) → ((atom_bb140a03707d5134) → (False))) := by
  intro h_pre_0 h_pre_1
  exact (@CanonLaw.Stage7.SacramentalProcedure.contradictory_baptism_status_is_rejected p ((h_atom_b661cd361b5f8080.mp h_pre_0)) ((h_atom_bb140a03707d5134.mp h_pre_1)))

theorem stage8_map_b20046c06895bcf5
    (p : CanonLaw.Stage7.SacramentalProcedure.PersonBaptismCase)
    (atom_b661cd361b5f8080 : Prop)
    (h_atom_b661cd361b5f8080 : atom_b661cd361b5f8080 ↔ (CanonLaw.Stage7.SacramentalProcedure.PersonBaptismCase.baptized p = false))
    (atom_9959e07107c3ac28 : Prop)
    (h_atom_9959e07107c3ac28 : atom_9959e07107c3ac28 ↔ (CanonLaw.Stage7.SacramentalProcedure.MayBringCanonicalAction p = true))
    (atom_bd824291e6770c8a : Prop)
    (h_atom_bd824291e6770c8a : atom_bd824291e6770c8a ↔ (CanonLaw.Stage7.SacramentalProcedure.OtherSacramentValidityGate p = false))
    (atom_9d569664b650777c : Prop)
    (h_atom_9d569664b650777c : atom_9d569664b650777c ↔ (CanonLaw.Stage7.SacramentalProcedure.PersonBaptismCase.proceduralStatus p =
  CanonLaw.BookVII.ProceduralRules.BaptismalStatus.unbaptized))
    : ((atom_b661cd361b5f8080) → ((atom_9959e07107c3ac28) ∧ ((atom_bd824291e6770c8a) ∧ (atom_9d569664b650777c)))) := by
  intro h_pre_0
  exact (And.intro ((h_atom_9959e07107c3ac28.mpr (@CanonLaw.Stage7.SacramentalProcedure.unbaptized_person_may_act_without_other_sacrament_validity p ((h_atom_b661cd361b5f8080.mp h_pre_0))).1)) ((And.intro ((h_atom_bd824291e6770c8a.mpr (@CanonLaw.Stage7.SacramentalProcedure.unbaptized_person_may_act_without_other_sacrament_validity p ((h_atom_b661cd361b5f8080.mp h_pre_0))).2.1)) ((h_atom_9d569664b650777c.mpr (@CanonLaw.Stage7.SacramentalProcedure.unbaptized_person_may_act_without_other_sacrament_validity p ((h_atom_b661cd361b5f8080.mp h_pre_0))).2.2)))))

theorem stage8_map_f01ffad9e5cdef6a
    (c : CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase)
    (atom_c475de6fe69718dd : Prop)
    (h_atom_c475de6fe69718dd : atom_c475de6fe69718dd ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase.inSeminary c = true))
    (atom_0642b1d1d3ce87e0 : Prop)
    (h_atom_0642b1d1d3ce87e0 : atom_0642b1d1d3ce87e0 ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase.rectorOrDelegate c = true))
    (atom_851161a8a861cf3d : Prop)
    (h_atom_851161a8a861cf3d : atom_851161a8a861cf3d ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase.matrimonialMatter c = false))
    (atom_b3002152e868d2d7 : Prop)
    (h_atom_b3002152e868d2d7 : atom_b3002152e868d2d7 ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.ResidentConfessionExceptionByCanon985 c = false))
    (atom_ccf3e0c70fc07175 : Prop)
    (h_atom_ccf3e0c70fc07175 : atom_ccf3e0c70fc07175 ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.RectorPastorRouteByCanon262 c = true))
    : ((atom_c475de6fe69718dd) → ((atom_0642b1d1d3ce87e0) → ((atom_851161a8a861cf3d) → ((atom_b3002152e868d2d7) → (atom_ccf3e0c70fc07175))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (h_atom_ccf3e0c70fc07175.mpr (@CanonLaw.Stage7.SeminaryConfessionIntegration.rector_route_when_exception_conditions_fail c ((h_atom_c475de6fe69718dd.mp h_pre_0)) ((h_atom_0642b1d1d3ce87e0.mp h_pre_1)) ((h_atom_851161a8a861cf3d.mp h_pre_2)) ((h_atom_b3002152e868d2d7.mp h_pre_3))))

theorem stage8_map_497afa3f80d92fc3
    (c : CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase)
    (atom_c475de6fe69718dd : Prop)
    (h_atom_c475de6fe69718dd : atom_c475de6fe69718dd ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase.inSeminary c = true))
    (atom_0642b1d1d3ce87e0 : Prop)
    (h_atom_0642b1d1d3ce87e0 : atom_0642b1d1d3ce87e0 ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase.rectorOrDelegate c = true))
    (atom_851161a8a861cf3d : Prop)
    (h_atom_851161a8a861cf3d : atom_851161a8a861cf3d ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase.matrimonialMatter c = false))
    (atom_a3e9bbe1c329127e : Prop)
    (h_atom_a3e9bbe1c329127e : atom_a3e9bbe1c329127e ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase.freelyRequested c = true))
    (atom_7b36c0992eae3a0b : Prop)
    (h_atom_7b36c0992eae3a0b : atom_7b36c0992eae3a0b ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase.particularCase c = true))
    (atom_25b87dd9fcaaa963 : Prop)
    (h_atom_25b87dd9fcaaa963 : atom_25b87dd9fcaaa963 ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.ResidentConfessionExceptionByCanon985 c = true))
    (atom_7280a8510c6cfc9d : Prop)
    (h_atom_7280a8510c6cfc9d : atom_7280a8510c6cfc9d ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.RectorPastorRouteByCanon262 c = false))
    : ((atom_c475de6fe69718dd) → ((atom_0642b1d1d3ce87e0) → ((atom_851161a8a861cf3d) → ((atom_a3e9bbe1c329127e) → ((atom_7b36c0992eae3a0b) → ((atom_25b87dd9fcaaa963) ∧ (atom_7280a8510c6cfc9d))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4
  exact (And.intro ((h_atom_25b87dd9fcaaa963.mpr (@CanonLaw.Stage7.SeminaryConfessionIntegration.resident_confession_exception_excludes_rector_route c ((h_atom_c475de6fe69718dd.mp h_pre_0)) ((h_atom_0642b1d1d3ce87e0.mp h_pre_1)) ((h_atom_851161a8a861cf3d.mp h_pre_2)) ((h_atom_a3e9bbe1c329127e.mp h_pre_3)) ((h_atom_7b36c0992eae3a0b.mp h_pre_4))).1)) ((h_atom_7280a8510c6cfc9d.mpr (@CanonLaw.Stage7.SeminaryConfessionIntegration.resident_confession_exception_excludes_rector_route c ((h_atom_c475de6fe69718dd.mp h_pre_0)) ((h_atom_0642b1d1d3ce87e0.mp h_pre_1)) ((h_atom_851161a8a861cf3d.mp h_pre_2)) ((h_atom_a3e9bbe1c329127e.mp h_pre_3)) ((h_atom_7b36c0992eae3a0b.mp h_pre_4))).2)))

theorem stage8_map_cde922dfcbc61ee5
    (atom_6f9c2456fda80dba : Prop)
    (h_atom_6f9c2456fda80dba : atom_6f9c2456fda80dba ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.ResidentConfessionExceptionByCanon985
    (CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "rector-1") (CanonLaw.Ontology.JuridicPersonId.mk "seminary-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "resident-1") (CanonLaw.Ontology.EventId.mk "confession-event-2") true true
      false true true) =
  true))
    (atom_fa8dc7d7aa3c4ecd : Prop)
    (h_atom_fa8dc7d7aa3c4ecd : atom_fa8dc7d7aa3c4ecd ↔ (CanonLaw.Stage7.SeminaryConfessionIntegration.RectorPastorRouteByCanon262
    (CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "rector-1") (CanonLaw.Ontology.JuridicPersonId.mk "seminary-1")
      (CanonLaw.Ontology.PhysicalPersonId.mk "resident-1") (CanonLaw.Ontology.EventId.mk "confession-event-2") true true
      false true true) =
  false))
    : ((atom_6f9c2456fda80dba) ∧ (atom_fa8dc7d7aa3c4ecd)) := by
  exact (And.intro ((h_atom_6f9c2456fda80dba.mpr (@CanonLaw.Stage7.SeminaryConfessionIntegration.resident_exception_counterexample).1)) ((h_atom_fa8dc7d7aa3c4ecd.mpr (@CanonLaw.Stage7.SeminaryConfessionIntegration.resident_exception_counterexample).2)))

theorem stage8_map_bcdd6473fb248ac2
    (c : CanonLaw.Stage7.SpecifiedFacultyIntegration.ConfirmationFacultyCase)
    (atom_bfccc9ec691c58f3 : Prop)
    (h_atom_bfccc9ec691c58f3 : atom_bfccc9ec691c58f3 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.ConfirmationFacultyCase.bishop c = true))
    (atom_7718bf8774d33050 : Prop)
    (h_atom_7718bf8774d33050 : atom_7718bf8774d33050 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.ConfirmationMinisterGateByCanon882 c = true))
    : ((atom_bfccc9ec691c58f3) → (atom_7718bf8774d33050)) := by
  intro h_pre_0
  exact (h_atom_7718bf8774d33050.mpr (@CanonLaw.Stage7.SpecifiedFacultyIntegration.bishop_route_does_not_depend_on_supplied_faculty c ((h_atom_bfccc9ec691c58f3.mp h_pre_0))))

theorem stage8_map_28d0fcaf08ddc530
    (c : CanonLaw.Stage7.SpecifiedFacultyIntegration.SpecifiedFacultyCase)
    (atom_1ae2ad0385bd4601 : Prop)
    (h_atom_1ae2ad0385bd4601 : atom_1ae2ad0385bd4601 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.SpecifiedFacultyCase.listedFacultyIsConfession c = false))
    (atom_76b6b35f9ea01b52 : Prop)
    (h_atom_76b6b35f9ea01b52 : atom_76b6b35f9ea01b52 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.FacultySuppliedByCanon144 c = false))
    : ((atom_1ae2ad0385bd4601) → (atom_76b6b35f9ea01b52)) := by
  intro h_pre_0
  exact (h_atom_76b6b35f9ea01b52.mpr (@CanonLaw.Stage7.SpecifiedFacultyIntegration.doubt_without_listed_faculty_does_not_supply_confession_faculty c ((h_atom_1ae2ad0385bd4601.mp h_pre_0))))

theorem stage8_map_40c008fbe857d8e9
    (c : CanonLaw.Stage7.SpecifiedFacultyIntegration.ConfirmationFacultyCase)
    (atom_0415385fdf0a24e9 : Prop)
    (h_atom_0415385fdf0a24e9 : atom_0415385fdf0a24e9 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.ConfirmationFacultyCase.priest c = true))
    (atom_2d2480d7d026a8cb : Prop)
    (h_atom_2d2480d7d026a8cb : atom_2d2480d7d026a8cb ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.ConfirmationFacultySuppliedByCanon144 c = true))
    (atom_7718bf8774d33050 : Prop)
    (h_atom_7718bf8774d33050 : atom_7718bf8774d33050 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.ConfirmationMinisterGateByCanon882 c = true))
    : ((atom_0415385fdf0a24e9) → ((atom_2d2480d7d026a8cb) → (atom_7718bf8774d33050))) := by
  intro h_pre_0 h_pre_1
  exact (h_atom_7718bf8774d33050.mpr (@CanonLaw.Stage7.SpecifiedFacultyIntegration.specified_confirmation_faculty_satisfies_canon882_gate c ((h_atom_0415385fdf0a24e9.mp h_pre_0)) ((h_atom_2d2480d7d026a8cb.mp h_pre_1))))

theorem stage8_map_4dce6e1121234d51
    (atom_71d03ed725efdb5b : Prop)
    (h_atom_71d03ed725efdb5b : atom_71d03ed725efdb5b ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.FacultySuppliedByCanon144
    (CanonLaw.Stage7.SpecifiedFacultyIntegration.SpecifiedFacultyCase.mk
      (CanonLaw.Ontology.EventId.mk "confession-event-1") true true false true true) =
  true))
    (atom_afce65306d522651 : Prop)
    (h_atom_afce65306d522651 : atom_afce65306d522651 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.AbsolutionMinisterGateByCanon966
    (CanonLaw.Stage7.SpecifiedFacultyIntegration.SpecifiedFacultyCase.mk
      (CanonLaw.Ontology.EventId.mk "confession-event-1") true true false true true) =
  true))
    : ((atom_71d03ed725efdb5b) ∧ (atom_afce65306d522651)) := by
  exact (And.intro ((h_atom_71d03ed725efdb5b.mpr (@CanonLaw.Stage7.SpecifiedFacultyIntegration.specified_faculty_positive_case).1)) ((h_atom_afce65306d522651.mpr (@CanonLaw.Stage7.SpecifiedFacultyIntegration.specified_faculty_positive_case).2)))

theorem stage8_map_39fd8801db4a7e83
    (c : CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterFacultyCase)
    (atom_e02996afc08c9e80 : Prop)
    (h_atom_e02996afc08c9e80 : atom_e02996afc08c9e80 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterFacultyCase.presbyter c = true))
    (atom_9f2d51137d441b72 : Prop)
    (h_atom_9f2d51137d441b72 : atom_9f2d51137d441b72 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.Canon883FacultySuppliedByCanon144 c = true))
    (atom_a4fd1061ce022229 : Prop)
    (h_atom_a4fd1061ce022229 : atom_a4fd1061ce022229 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterFacultyCase.baptizesPastInfancyOrReceivesFullCommunion
    c =
  true))
    (atom_3d2b2ec8e78eccff : Prop)
    (h_atom_3d2b2ec8e78eccff : atom_3d2b2ec8e78eccff ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterFacultyCase.sameRecipient c = true))
    (atom_b44e553516e3628f : Prop)
    (h_atom_b44e553516e3628f : atom_b44e553516e3628f ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterRouteByCanons144And883 c = true))
    : ((atom_e02996afc08c9e80) → ((atom_9f2d51137d441b72) → ((atom_a4fd1061ce022229) → ((atom_3d2b2ec8e78eccff) → (atom_b44e553516e3628f))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (h_atom_b44e553516e3628f.mpr (@CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_canon883_faculty_composes_with_recipient_conditions c ((h_atom_e02996afc08c9e80.mp h_pre_0)) ((h_atom_9f2d51137d441b72.mp h_pre_1)) ((h_atom_a4fd1061ce022229.mp h_pre_2)) ((h_atom_3d2b2ec8e78eccff.mp h_pre_3))))

theorem stage8_map_9f5801f3637a30ee
    (c : CanonLaw.Stage7.SpecifiedFacultyIntegration.SpecifiedFacultyCase)
    (atom_a6fc3a20c6e95a22 : Prop)
    (h_atom_a6fc3a20c6e95a22 : atom_a6fc3a20c6e95a22 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.SpecifiedFacultyCase.priest c = true))
    (atom_9dd8d380f01206a4 : Prop)
    (h_atom_9dd8d380f01206a4 : atom_9dd8d380f01206a4 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.FacultySuppliedByCanon144 c = true))
    (atom_15e2f492fa2ad5de : Prop)
    (h_atom_15e2f492fa2ad5de : atom_15e2f492fa2ad5de ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.AbsolutionMinisterGateByCanon966 c = true))
    : ((atom_a6fc3a20c6e95a22) → ((atom_9dd8d380f01206a4) → (atom_15e2f492fa2ad5de))) := by
  intro h_pre_0 h_pre_1
  exact (h_atom_15e2f492fa2ad5de.mpr (@CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_confession_faculty_satisfies_canon966_gate c ((h_atom_a6fc3a20c6e95a22.mp h_pre_0)) ((h_atom_9dd8d380f01206a4.mp h_pre_1))))

theorem stage8_map_f45acc3aa330e689
    (c : CanonLaw.Stage7.SpecifiedFacultyIntegration.SpecifiedFacultyCase)
    (atom_d9abe08d1cb3f1e0 : Prop)
    (h_atom_d9abe08d1cb3f1e0 : atom_d9abe08d1cb3f1e0 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.SpecifiedFacultyCase.priest c = false))
    (atom_9dd8d380f01206a4 : Prop)
    (h_atom_9dd8d380f01206a4 : atom_9dd8d380f01206a4 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.FacultySuppliedByCanon144 c = true))
    (atom_ecb21637426b06b0 : Prop)
    (h_atom_ecb21637426b06b0 : atom_ecb21637426b06b0 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.AbsolutionMinisterGateByCanon966 c = false))
    : ((atom_d9abe08d1cb3f1e0) → ((atom_9dd8d380f01206a4) → (atom_ecb21637426b06b0))) := by
  intro h_pre_0 h_pre_1
  exact (h_atom_ecb21637426b06b0.mpr (@CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_faculty_without_priest_fails_minister_gate c ((h_atom_d9abe08d1cb3f1e0.mp h_pre_0)) ((h_atom_9dd8d380f01206a4.mp h_pre_1))))

theorem stage8_map_ed7379ff9b615278
    (c : CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterFacultyCase)
    (atom_e02996afc08c9e80 : Prop)
    (h_atom_e02996afc08c9e80 : atom_e02996afc08c9e80 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterFacultyCase.presbyter c = true))
    (atom_9f2d51137d441b72 : Prop)
    (h_atom_9f2d51137d441b72 : atom_9f2d51137d441b72 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.Canon883FacultySuppliedByCanon144 c = true))
    (atom_a4fd1061ce022229 : Prop)
    (h_atom_a4fd1061ce022229 : atom_a4fd1061ce022229 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterFacultyCase.baptizesPastInfancyOrReceivesFullCommunion
    c =
  true))
    (atom_d1c0b0d5d8f76a2c : Prop)
    (h_atom_d1c0b0d5d8f76a2c : atom_d1c0b0d5d8f76a2c ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterFacultyCase.sameRecipient c = false))
    (atom_a0c0602e86400c22 : Prop)
    (h_atom_a0c0602e86400c22 : atom_a0c0602e86400c22 ↔ (CanonLaw.Stage7.SpecifiedFacultyIntegration.InitiatingPresbyterRouteByCanons144And883 c = false))
    : ((atom_e02996afc08c9e80) → ((atom_9f2d51137d441b72) → ((atom_a4fd1061ce022229) → ((atom_d1c0b0d5d8f76a2c) → (atom_a0c0602e86400c22))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3
  exact (h_atom_a0c0602e86400c22.mpr (@CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_faculty_without_same_recipient_is_blocked c ((h_atom_e02996afc08c9e80.mp h_pre_0)) ((h_atom_9f2d51137d441b72.mp h_pre_1)) ((h_atom_a4fd1061ce022229.mp h_pre_2)) ((h_atom_d1c0b0d5d8f76a2c.mp h_pre_3))))

theorem stage8_map_4c4edb16221c8c2c
    (c : CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase)
    (atom_29fc62b265ea0806 : Prop)
    (h_atom_29fc62b265ea0806 : atom_29fc62b265ea0806 ↔ (CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase.ordinaryGate c = true))
    (atom_141a4aca16197cff : Prop)
    (h_atom_141a4aca16197cff : atom_141a4aca16197cff ↔ (CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase.qualifyingDisciplinaryLaw c = true))
    (atom_f4f61a42ee979733 : Prop)
    (h_atom_f4f61a42ee979733 : atom_f4f61a42ee979733 ↔ (CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase.difficultRecourse c = true))
    (atom_62695820cd48d563 : Prop)
    (h_atom_62695820cd48d563 : atom_62695820cd48d563 ↔ (CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase.graveHarmDelay c = true))
    (atom_3ec2899dda88db36 : Prop)
    (h_atom_3ec2899dda88db36 : atom_3ec2899dda88db36 ↔ (CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase.seeUsuallyGrants c = true))
    (atom_e33fc6e98f1581cf : Prop)
    (h_atom_e33fc6e98f1581cf : atom_e33fc6e98f1581cf ↔ (CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase.lostClericalState c = true))
    (atom_090fa170d6667068 : Prop)
    (h_atom_090fa170d6667068 : atom_090fa170d6667068 ↔ (CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase.invalidOrdinationDeclaration c = false))
    (atom_74b346e770c75f1d : Prop)
    (h_atom_74b346e770c75f1d : atom_74b346e770c75f1d ↔ (CanonLaw.Stage7.UrgentDispensationIntegration.CelibacyNotImpliedByCanon291 c = true))
    (atom_b1865c86c4d4be4a : Prop)
    (h_atom_b1865c86c4d4be4a : atom_b1865c86c4d4be4a ↔ (CanonLaw.Stage7.UrgentDispensationIntegration.UrgentOrdinaryRouteByCanon87 c = false))
    : ((atom_29fc62b265ea0806) → ((atom_141a4aca16197cff) → ((atom_f4f61a42ee979733) → ((atom_62695820cd48d563) → ((atom_3ec2899dda88db36) → ((atom_e33fc6e98f1581cf) → ((atom_090fa170d6667068) → ((atom_74b346e770c75f1d) ∧ (atom_b1865c86c4d4be4a))))))))) := by
  intro h_pre_0 h_pre_1 h_pre_2 h_pre_3 h_pre_4 h_pre_5 h_pre_6
  exact (And.intro ((h_atom_74b346e770c75f1d.mpr (@CanonLaw.Stage7.UrgentDispensationIntegration.canon291_exception_blocks_urgent_ordinary_route c ((h_atom_29fc62b265ea0806.mp h_pre_0)) ((h_atom_141a4aca16197cff.mp h_pre_1)) ((h_atom_f4f61a42ee979733.mp h_pre_2)) ((h_atom_62695820cd48d563.mp h_pre_3)) ((h_atom_3ec2899dda88db36.mp h_pre_4)) ((h_atom_e33fc6e98f1581cf.mp h_pre_5)) ((h_atom_090fa170d6667068.mp h_pre_6))).1)) ((h_atom_b1865c86c4d4be4a.mpr (@CanonLaw.Stage7.UrgentDispensationIntegration.canon291_exception_blocks_urgent_ordinary_route c ((h_atom_29fc62b265ea0806.mp h_pre_0)) ((h_atom_141a4aca16197cff.mp h_pre_1)) ((h_atom_f4f61a42ee979733.mp h_pre_2)) ((h_atom_62695820cd48d563.mp h_pre_3)) ((h_atom_3ec2899dda88db36.mp h_pre_4)) ((h_atom_e33fc6e98f1581cf.mp h_pre_5)) ((h_atom_090fa170d6667068.mp h_pre_6))).2)))

theorem stage8_map_27a021557717c56c
    (atom_40e19ee34479171c : Prop)
    (h_atom_40e19ee34479171c : atom_40e19ee34479171c ↔ (CanonLaw.Stage7.UrgentDispensationIntegration.CelibacyNotImpliedByCanon291
    (CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "ordinary-2") (CanonLaw.Ontology.PhysicalPersonId.mk "cleric-1")
      (CanonLaw.Ontology.EventId.mk "urgent-dispensation-event-1") true false true true true true true false) =
  true))
    (atom_84692efcf31157f3 : Prop)
    (h_atom_84692efcf31157f3 : atom_84692efcf31157f3 ↔ (CanonLaw.Stage7.UrgentDispensationIntegration.UrgentOrdinaryRouteByCanon87
    (CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase.mk
      (CanonLaw.Ontology.PhysicalPersonId.mk "ordinary-2") (CanonLaw.Ontology.PhysicalPersonId.mk "cleric-1")
      (CanonLaw.Ontology.EventId.mk "urgent-dispensation-event-1") true false true true true true true false) =
  false))
    : ((atom_40e19ee34479171c) ∧ (atom_84692efcf31157f3)) := by
  exact (And.intro ((h_atom_40e19ee34479171c.mpr (@CanonLaw.Stage7.UrgentDispensationIntegration.urgent_route_exception_counterexample).1)) ((h_atom_84692efcf31157f3.mpr (@CanonLaw.Stage7.UrgentDispensationIntegration.urgent_route_exception_counterexample).2)))
