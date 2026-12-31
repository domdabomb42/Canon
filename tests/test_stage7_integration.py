import json
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


class Stage7IntegrationRegistryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.registry = json.loads(
            (ROOT / "review/stage7/integration-registry.json").read_text(encoding="utf-8")
        )

    def test_registry_covers_seven_book_candidate_inventory(self):
        self.assertEqual(self.registry["schema_version"], 1)
        self.assertEqual(self.registry["scope"]["books"], list(range(1, 8)))
        self.assertEqual(self.registry["scope"]["stage2_candidate_rows"], 1087)
        self.assertEqual(self.registry["scope"]["stage4_existing_bridge_rows"], 1)
        self.assertEqual(self.registry["scope"]["stage7_batch_added_dependencies"], 2)
        self.assertEqual(self.registry["scope"]["stage7_bridged_stage2_dependencies"], 34)
        self.assertEqual(self.registry["scope"]["stage2_interaction_bridge_rows"], 1)
        self.assertEqual(len(self.registry["dependencies"]), 1091)
        self.assertEqual(self.registry["scope"]["cross_book_candidate_rows"], 258)
        self.assertEqual(self.registry["scope"]["cross_book_unique_source_target_pairs"], 191)

    def test_every_candidate_has_conservative_classification(self):
        allowed = {"integrated", "partial", "external", "blocked"}
        self.assertEqual(
            {d["status"] for d in self.registry["dependencies"]},
            {"integrated", "partial", "external", "blocked"},
        )
        self.assertTrue(all(d["status"] in allowed for d in self.registry["dependencies"]))
        self.assertEqual(
            self.registry["dependency_counts"],
            {"blocked": 2, "external": 78, "integrated": 48, "partial": 963},
        )
        self.assertEqual(len(self.registry["unbridged_formalized_targets"]), 977)
        self.assertFalse(self.registry["scope"]["semantic_correctness_certified"])
        self.assertFalse(self.registry["scope"]["law_in_force_certified"])
        ids = [d["dependency_id"] for d in self.registry["dependencies"]]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertEqual(len(self.registry["external_premises"]), 82)
        self.assertTrue(all(p["status"] == "external" for p in self.registry["external_premises"]))
        self.assertEqual(len(self.registry["existing_cross_canon_integrations"]), 132)
        self.assertEqual(self.registry["integration_declaration_counts"], {"integrated": 128, "partial": 4})
        integrations = self.registry["existing_cross_canon_integrations"]
        self.assertTrue(all("endpoint_validation" in row for row in integrations))
        self.assertTrue(all(
            row["endpoint_validation"]["valid"]
            for row in integrations if row["status"] == "integrated"
        ))
        stage7 = [row for row in integrations if row["declaration"].startswith("CanonLaw.Stage7.")]
        self.assertTrue(stage7)
        self.assertTrue(all(row["endpoint_validation"]["valid"] for row in stage7))
        self.assertTrue(all(
            row["endpoint_validation"]["endpoint"]["lean_file"] == row["file"]
            for row in stage7
        ))
        bridges = [d for d in self.registry["dependencies"] if d["dependency_id"].startswith("stage7-")]
        self.assertEqual(len(bridges), 2)
        self.assertTrue(all(d["status"] == "integrated" and d["cross_book"] for d in bridges))
        by_pair = {(p["source_book"], p["target_book"]): p for p in self.registry["book_pair_coverage"]}
        self.assertIn("CanonLaw.ContinuationInteractions.minor_penal_boundary",
                      by_pair[(1, 6)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.SacramentalProcedure.unbaptized_person_may_act_without_other_sacrament_validity",
                      by_pair[(7, 4)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.AdministratorOfficeIntegration.missed_profession_does_not_alter_the_local_power_gate",
                      by_pair[(2, 3)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.ContractEvidenceIntegration.canon1290_exception_and_canon1547_evidence_route_are_distinct",
                      by_pair[(5, 7)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.LiturgicalEditionIntegration.adaptation_recognition_is_not_translation_confirmation",
                      by_pair[(3, 4)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_confession_faculty_satisfies_canon966_gate",
                      by_pair[(1, 4)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.OrdinaryCompetenceIntegration.reservation_blocks_local_power_despite_named_competence",
                      by_pair[(1, 2)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.PastoralConfirmationIntegration.death_faculty_does_not_require_entrusted_parish_function",
                      by_pair[(2, 4)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.ParishGoodsIntegration.administration_duty_does_not_validate_extraordinary_act",
                      by_pair[(2, 5)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.SeminaryConfessionIntegration.resident_confession_exception_excludes_rector_route",
                      by_pair[(2, 4)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.OrdinaryClassificationIntegration.contrary_indication_blocks_only_default_analogy",
                      by_pair[(1, 2)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.CollectionCompetenceIntegration.seminary_tax_power_does_not_supply_collection_competence",
                      by_pair[(2, 5)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.SpecifiedFacultyIntegration.specified_confirmation_faculty_satisfies_canon882_gate",
                      by_pair[(1, 4)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.SpecifiedFacultyIntegration.supplied_faculty_without_same_recipient_is_blocked",
                      by_pair[(1, 4)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.MarriageRegisterIntegration.secret_marriage_uses_only_special_register_route",
                      by_pair[(2, 4)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.PiousGoodsIntegration.contrary_clause_does_not_remove_oversight_or_executor_competence",
                      by_pair[(2, 5)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.ConsentProcedureIntegration.absent_majority_blocks_dependent_consent_condition",
                      by_pair[(2, 1)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.ParishGoodsIntegration.parish_duty_does_not_authorize_stable_patrimony_gift",
                      by_pair[(2, 5)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.UrgentDispensationIntegration.canon291_exception_blocks_urgent_ordinary_route",
                      by_pair[(1, 2)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.InstituteChurchPermissionIntegration.institute_right_without_church_permissions_is_insufficient",
                      by_pair[(2, 4)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.OfferingRecordsIntegration.foundation_record_does_not_imply_mass_register",
                      by_pair[(5, 4)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.ExecutionPrescriptionIntegration.issued_decree_does_not_defeat_execution_prescription",
                      by_pair[(6, 7)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.PenalIntegration.c1720_ready_without_just_reasons_fails_c1342_gate",
                      by_pair[(6, 7)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.FinanceOfficerIntegration.delegated_function_without_expense_authorization_is_blocked",
                      by_pair[(5, 2)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.FoundationPurposeIntegration.competent_erection_without_ecclesial_purpose_is_insufficient",
                      by_pair[(5, 1)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.AlienationPermissionIntegration.diocesan_consent_without_holy_see_permission_is_insufficient",
                      by_pair[(5, 2)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.ClergySupportIntegration.alternative_arrangement_does_not_remove_remuneration_right",
                      by_pair[(5, 2)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.ConfirmationRegisterIntegration.notice_without_available_register_does_not_establish_entry",
                      by_pair[(4, 2)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.ConfirmationRegisterIntegration.ordination_notice_without_register_does_not_establish_entry",
                      by_pair[(4, 2)]["integrating_theorems"])
        self.assertIn("CanonLaw.Stage7.PastoralAnointingIntegration.other_priest_liceity_does_not_transfer_pastor_function",
                      by_pair[(2, 4)]["integrating_theorems"])

    def test_stage5_and_public_interface_are_recorded(self):
        self.assertIn("CIC:1675:whole:all", " ".join(self.registry["stage5"]["available_book_iv_vii_routes"]))
        self.assertEqual(len(self.registry["stage5"]["case_gated_routes"]), 3)
        self.assertEqual(len(self.registry["stage5"]["recorded_version_boundaries"]), 1)
        self.assertTrue(all(r["status"] == "integrated" for r in self.registry["stage5"]["case_gated_routes"]))
        self.assertEqual(len(self.registry["stage5"]["version_scoped_dependencies"]), 1)
        self.assertFalse(self.registry["stage5"]["version_scoped_dependencies"][0]["stage5_selector_available"])
        self.assertIn(
            "CanonLaw.Stage7.PenalIntegration.PenalMatter",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.SacramentalProcedure.PersonBaptismCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.ClergySupportIntegration.ClergySupportCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.ConfirmationRegisterIntegration.ConfirmationRegisterCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.AdministratorOfficeIntegration.AdministratorAssumptionCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.ContractEvidenceIntegration.ContractEvidenceCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.LiturgicalEditionIntegration.LiturgicalEditionCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.SpecifiedFacultyIntegration.SpecifiedFacultyCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.OrdinaryCompetenceIntegration.OrdinaryCompetenceCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.PastoralConfirmationIntegration.PastoralConfirmationCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.ParishGoodsIntegration.ParishGoodsCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.SeminaryConfessionIntegration.SeminaryConfessionCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.OrdinaryClassificationIntegration.ChurchJurisdictionCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.CollectionCompetenceIntegration.CollectionCompetenceCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.MarriageRegisterIntegration.MarriageRegisterCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.PiousGoodsIntegration.PiousGoodsCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.ConsentProcedureIntegration.ConsentProcedureCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.UrgentDispensationIntegration.UrgentDispensationCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.InstituteChurchPermissionIntegration.InstituteChurchCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.OfferingRecordsIntegration.OfferingRecordsCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.ExecutionPrescriptionIntegration.DecreeExecutionCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.FinanceOfficerIntegration.FinanceOfficerCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.FoundationPurposeIntegration.FoundationPurposeCase",
            self.registry["stage7_public_interfaces"],
        )
        self.assertIn(
            "CanonLaw.Stage7.AlienationPermissionIntegration.AlienationCase",
            self.registry["stage7_public_interfaces"],
        )

    def test_stage4_coverage_is_hash_pinned_for_all_seven_books(self):
        coverage = self.registry["stage4_coverage"]
        self.assertEqual([entry["book"] for entry in coverage], list(range(1, 8)))
        self.assertEqual(sum(entry["provision_rows"] for entry in coverage), 3770)
        self.assertTrue(all(len(entry["sha256"]) == 64 for entry in coverage))
        self.assertTrue(all(entry["legislative_applicability_certified"] is False for entry in coverage))

    def test_lean_edge_audit_limit_is_not_mistaken_for_no_dependencies(self):
        graph = self.registry["lean_dependency_graph"]
        self.assertEqual(graph["audited_declarations"], 7520)
        self.assertEqual(graph["direct_audited_declaration_edges"], 3520)
        self.assertEqual(graph["cross_canon_declaration_edges_reported"], 0)
        self.assertFalse(graph["semantic_correctness_certified"])

    def test_penal_bridge_contains_positive_negative_and_exception_theorems(self):
        source = (ROOT / "CanonLaw/Stage7/PenalIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("decree_procedure_readiness_requires_external_violation", source)
        self.assertIn("procedure_ready_does_not_establish_grave_imputability", source)
        self.assertIn("same_matter_procedure_without_liability_threshold", source)
        self.assertIn("mitigation_blocks_automatic_route", source)
        self.assertIn("c1720_procedure_supplies_c1342_procedure_premise", source)
        self.assertIn("c1720_ready_without_just_reasons_fails_c1342_gate", source)

        self.assertNotRegex(source, r"\b(sorry|admit|axiom)\b")
        sacramental = (ROOT / "CanonLaw/Stage7/SacramentalProcedure.lean").read_text(encoding="utf-8")
        self.assertIn("unbaptized_person_may_act_without_other_sacrament_validity", sacramental)
        self.assertIn("contradictory_baptism_status_is_rejected", sacramental)
        self.assertNotRegex(sacramental, r"\b(sorry|admit|axiom)\b")
        administrator = (ROOT / "CanonLaw/Stage7/AdministratorOfficeIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("timely_profession_and_accepted_election_keep_both_predicates", administrator)
        self.assertIn("missed_profession_does_not_alter_the_local_power_gate", administrator)
        self.assertIn("profession_duty_alone_does_not_establish_power", administrator)
        self.assertNotRegex(administrator, r"\b(sorry|admit|axiom)\b")
        contract_evidence = (ROOT / "CanonLaw/Stage7/ContractEvidenceIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("canon1290_exception_and_canon1547_evidence_route_are_distinct", contract_evidence)
        self.assertIn("received_contract_norms_do_not_supply_evidence_direction", contract_evidence)
        self.assertNotRegex(contract_evidence, r"\b(sorry|admit|axiom)\b")
        liturgical = (ROOT / "CanonLaw/Stage7/LiturgicalEditionIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("translation_publication_gate_requires_roman_confirmation", liturgical)
        self.assertIn("adaptation_recognition_is_not_translation_confirmation", liturgical)
        self.assertIn("adaptation_without_recognition_is_blocked", liturgical)
        self.assertNotRegex(liturgical, r"\b(sorry|admit|axiom)\b")
        faculty = (ROOT / "CanonLaw/Stage7/SpecifiedFacultyIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("supplied_confession_faculty_satisfies_canon966_gate", faculty)
        self.assertIn("doubt_without_listed_faculty_does_not_supply_confession_faculty", faculty)
        self.assertIn("supplied_faculty_without_priest_fails_minister_gate", faculty)
        self.assertNotRegex(faculty, r"\b(sorry|admit|axiom)\b")
        ordinary = (ROOT / "CanonLaw/Stage7/OrdinaryCompetenceIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("diocesan_competence_and_local_conditions_establish_power", ordinary)
        self.assertIn("reservation_blocks_local_power_despite_named_competence", ordinary)
        self.assertNotRegex(ordinary, r"\b(sorry|admit|axiom)\b")
        pastoral = (ROOT / "CanonLaw/Stage7/PastoralConfirmationIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("entrusted_pastor_and_death_faculty_coincide_in_case", pastoral)
        self.assertIn("death_faculty_does_not_require_entrusted_parish_function", pastoral)
        self.assertNotRegex(pastoral, r"\b(sorry|admit|axiom)\b")
        parish_goods = (ROOT / "CanonLaw/Stage7/ParishGoodsIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("pastor_administrator_duty_set", parish_goods)
        self.assertIn("administration_duty_does_not_validate_extraordinary_act", parish_goods)
        self.assertIn("parish_administration_does_not_grant_litigation_permission", parish_goods)
        self.assertIn("parish_duty_does_not_authorize_stable_patrimony_gift", parish_goods)
        self.assertIn("parish_administration_with_workers_has_labor_duties", parish_goods)
        self.assertNotRegex(parish_goods, r"\b(sorry|admit|axiom)\b")
        seminary = (ROOT / "CanonLaw/Stage7/SeminaryConfessionIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("resident_confession_exception_excludes_rector_route", seminary)
        self.assertIn("rector_route_when_exception_conditions_fail", seminary)
        self.assertNotRegex(seminary, r"\b(sorry|admit|axiom)\b")
        ordinary_classification = (ROOT / "CanonLaw/Stage7/OrdinaryClassificationIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("equivalent_head_positive_joint_classification", ordinary_classification)
        self.assertIn("contrary_indication_blocks_only_default_analogy", ordinary_classification)
        self.assertNotRegex(ordinary_classification, r"\b(sorry|admit|axiom)\b")
        collection = (ROOT / "CanonLaw/Stage7/CollectionCompetenceIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("distinct_competences_and_remittance_route", collection)
        self.assertIn("seminary_tax_power_does_not_supply_collection_competence", collection)
        self.assertNotRegex(collection, r"\b(sorry|admit|axiom)\b")
        marriage_register = (ROOT / "CanonLaw/Stage7/MarriageRegisterIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("secret_marriage_uses_only_special_register_route", marriage_register)
        self.assertIn("ordinary_marriage_uses_status_register_route", marriage_register)
        self.assertNotRegex(marriage_register, r"\b(sorry|admit|axiom)\b")
        pious = (ROOT / "CanonLaw/Stage7/PiousGoodsIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("pious_donation_oversight_and_execution_route", pious)
        self.assertIn("contrary_clause_does_not_remove_oversight_or_executor_competence", pious)
        self.assertIn("sameOrdinary", pious)
        self.assertIn("sameDisposition", pious)
        self.assertNotRegex(pious, r"\b(sorry|admit|axiom)\b")
        marriage = (ROOT / "CanonLaw/Stage7/MarriageRegisterIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("sameParty", marriage)
        self.assertIn("sameMarriage", marriage)
        self.assertNotRegex(marriage, r"\b(sorry|admit|axiom)\b")
        confirmation_register = (ROOT / "CanonLaw/Stage7/ConfirmationRegisterIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("samePerson", confirmation_register)
        self.assertIn("sameEvent", confirmation_register)
        self.assertIn("sameParish", confirmation_register)
        self.assertNotRegex(confirmation_register, r"\b(sorry|admit|axiom)\b")
        consent = (ROOT / "CanonLaw/Stage7/ConsentProcedureIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("canon127_group_consent_supplies_canon627_condition", consent)
        self.assertIn("absent_majority_blocks_dependent_consent_condition", consent)
        self.assertNotRegex(consent, r"\b(sorry|admit|axiom)\b")
        urgent = (ROOT / "CanonLaw/Stage7/UrgentDispensationIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("canon291_exception_blocks_urgent_ordinary_route", urgent)
        self.assertIn("urgent_route_exception_counterexample", urgent)
        self.assertNotRegex(urgent, r"\b(sorry|admit|axiom)\b")
        institute = (ROOT / "CanonLaw/Stage7/InstituteChurchPermissionIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("institute_right_and_construction_permissions_compose", institute)
        self.assertIn("institute_right_without_church_permissions_is_insufficient", institute)
        self.assertNotRegex(institute, r"\b(sorry|admit|axiom)\b")
        records = (ROOT / "CanonLaw/Stage7/OfferingRecordsIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("mass_offerings_receive_both_record_routes", records)
        self.assertIn("foundation_record_does_not_imply_mass_register", records)
        self.assertNotRegex(records, r"\b(sorry|admit|axiom)\b")
        execution = (ROOT / "CanonLaw/Stage7/ExecutionPrescriptionIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("issued_decree_does_not_defeat_execution_prescription", execution)
        self.assertIn("expired_execution_counterexample", execution)
        self.assertIn("proposedDecision = c.prescription.base.decision", execution)
        self.assertIn("proposedExecutionAction = c.prescription.base.executionAction", execution)
        self.assertIn("wrong_decision_blocks_modeled_route", execution)
        self.assertIn("wrong_execution_action_blocks_modeled_route", execution)
        self.assertIn("unreviewed_case_blocks_modeled_route", execution)
        self.assertNotRegex(execution, r"\b(sorry|admit|axiom)\b")
        finance = (ROOT / "CanonLaw/Stage7/FinanceOfficerIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("appointed_officer_delegation_and_accounting_route", finance)
        self.assertIn("delegated_function_without_expense_authorization_is_blocked", finance)
        self.assertNotRegex(finance, r"\b(sorry|admit|axiom)\b")
        foundation = (ROOT / "CanonLaw/Stage7/FoundationPurposeIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("canon114_purpose_derives_canon1303_purpose_input", foundation)
        self.assertIn("competent_erection_without_ecclesial_purpose_is_insufficient", foundation)
        self.assertNotRegex(foundation, r"\b(sorry|admit|axiom)\b")
        alienation = (ROOT / "CanonLaw/Stage7/AlienationPermissionIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("diocesan_and_institute_alienation_gates_compose", alienation)
        self.assertIn("diocesan_consent_without_holy_see_permission_is_insufficient", alienation)
        self.assertNotRegex(alienation, r"\b(sorry|admit|axiom)\b")
        root = (ROOT / "CanonLaw.lean").read_text(encoding="utf-8")
        self.assertIn("import CanonLaw.Stage7.PenalIntegration", root)
        penal = (ROOT / "CanonLaw/Stage7/PenalIntegration.lean").read_text(encoding="utf-8")
        self.assertIn("sameOffender", penal)
        self.assertIn("sameOffense", penal)
        self.assertNotRegex(penal, r"\b(sorry|admit|axiom)\b")

    def test_high_risk_handoffs_have_version_scoped_exact_stage4_clause_links(self):
        by_id = {row["dependency_id"]: row for row in self.registry["dependencies"]}
        expected_counts = {
            "stage2-116f2bb64e706738": 6,
            "stage4-bridge-bookvii-bookvi-canon1728-1342": 2,
            "stage7-bridge-bookvi-bookvii-penal": 3,
            "stage2-d684c53d14fe0ea9": 3,
        }
        for dependency_id, count in expected_counts.items():
            links = by_id[dependency_id].get("stage4_clause_links", [])
            self.assertEqual(len(links), count)
            self.assertTrue(all(link.get("stable_id") for link in links))
            self.assertTrue(all(len(link.get("source_sha256", "")) == 64 for link in links))
            self.assertTrue(all(len(link.get("source_clause_sha256", "")) == 64
                                for link in links))
        c1342_c1720 = by_id["stage2-116f2bb64e706738"]["stage4_clause_links"]
        self.assertEqual({link.get("source_version_scope") for link in c1342_c1720
                          if link["canon"] == 1342}, {
            "1983 original text; Stage 7 Book VI input is not edition-selecting",
            "Pascite 2021 text; Stage 7 Book VI input is not edition-selecting",
        })
        c535 = by_id["stage2-d684c53d14fe0ea9"]["stage4_clause_links"]
        self.assertEqual({link["stable_id"] for link in c535 if link["canon"] == 535}, {
            "CIC:535:p2@archive-be259afe3e25",
            "CIC:535:p2@CIC:535:p2:de_concordia_2016",
        })


if __name__ == "__main__":
    unittest.main()
