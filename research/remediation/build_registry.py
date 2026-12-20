#!/usr/bin/env python3
"""Rebuild the remediation register from the immutable 2026-12-19 audit."""
from __future__ import annotations

import csv
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BASE = ROOT / "research" / "spot-check"
OUT = Path(__file__).resolve().parent

REMEDIATION_OVERRIDES = {
    "BASE-S4-038": "Stage 4 c. 895 register predicate now includes the notice to the parish of baptism; generated coverage and boundary theorem updated.",
    "BASE-S4-056": "Stage 4 c. 847 predicate now requires recent oil when old oil is not used and limits old-oil use to necessity; positive and negative Lean cases pass.",
    "BASE-S4-028": "Stage 4 c. 605 now models diocesan-bishop discernment of entrusted gifts and assistance to promoters, including proposal expression, suitable statutes, and use of general norms; targeted module build and Book II inventory regression passed. Applicability and English alignment remain unverified.",
    "BASE-S4-070": "Stage 4 c. 819 now conditions the sending duty on institutional good, the listed candidates' outstanding qualities, and destination to a university or ecclesiastical faculty; targeted build and source omission fixture passed.",
    "BASE-S4-078": "Stage 4 c. 580 now requires both competent aggregating-institute authority and preservation of the aggregated institute's canonical autonomy; a negative boundary theorem, targeted build, and Book II inventory regression passed.",
    "BASE-S4-092": "Stage 4 c. 827 §4 now gates church/oratory display, sale, or distribution of works treating religion or morals on competent ecclesiastical approval; positive and boundary fixture cases and targeted build passed.",
    "BASE-S4-091": "Stage 4 c. 455 §2 now separates valid adoption by plenary two-thirds vote from force of law, which also requires recognition and legitimate promulgation; recognition/promulgation boundary theorems and Book II inventory regression passed. Vote denominator and legislative applicability remain uncertified.",
    "BASE-S4-098": "Stage 4 c. 515 §2 now covers parish erection, suppression, and notable alteration by the diocesan bishop after hearing the presbyteral council; missing-hearing boundary, targeted build, fixture, and Book II inventory regression passed.",
    "BASE-S4-116": "Stage 4 c. 216 now models the faithful's scoped right to promote or sustain apostolic action separately from the competent-consent condition for using the Catholic name; targeted fixture and Book II source-mapping regression passed.",
    "BASE-S4-002": "The c. 1207 source model remains in WorshipAndSacredPlaces; generated coverage now identifies the c. 1207 boundary theorem in BookIVSubstantive. The per-declaration module mapping and immutable-link regression pass.",
    "BASE-S4-003": "The c. 1049 source model remains in HolyOrders; generated coverage now identifies the c. 1049 theorem in BookIVSubstantive. The per-declaration module mapping and immutable-link regression pass; penal-law interpretation remains outside this disposition.",
    "BASE-S4-008": "The c. 1279 source model remains in EcclesiasticalAdministration; generated Book V coverage now identifies the clause theorem in BookVSubstantive. The per-declaration module mapping and Book V regression pass.",
    "BASE-S4-020": "The c. 1170 source model remains in WorshipAndSacredPlaces; generated coverage now identifies the recipient-boundary theorem in BookIVSubstantive. The per-declaration module mapping and immutable-link regression pass.",
    "BASE-S4-052": "The c. 1169 source model remains in WorshipAndSacredPlaces; generated coverage now identifies the minister/reservation theorem in BookIVSubstantive. The per-declaration module mapping and immutable-link regression pass.",
    "BASE-S4-065": "The c. 1241 source model remains in WorshipAndSacredPlaces; generated coverage now identifies the ownership-boundary theorem in BookIVSubstantive. The per-declaration module mapping and immutable-link regression pass.",
    "BASE-S4-071": "Stage 4 c. 443 §1, 3° now makes the special-function appointment by the Apostolic See or Episcopal Conference and exercise within the territory explicit premises before deriving the call and deliberative vote. Exact source context, targeted Lean build, positive/boundary fixture, and Book II inventory regression passed; legal interpretation and law-in-force status are not certified.",
    "BASE-S4-079": "Stage 4 c. 1125 §1, 3° now records the full source instruction content: both parties are instructed about the ends and essential properties of marriage that neither contracting party is to exclude. The targeted fixture and Book IV source-mapping regression passed; it does not assert actual exclusion, validity, nullity, or law-in-force status.",
    "BASE-S4-136": "The original 1983 and revised c. 1355 §1, 1° models now have distinct remission-authority routes for the Ordinary who promoted the trial and the Ordinary who imposed or declared the penalty by decree personally or through another. Versioned source and boundary regressions passed; legislative applicability and penal-law interpretation remain uncertified.",
    "BASE-S4-001": "Stage 4 c. 463 §1 now represents the call/participation duty and the conditional selection routes for lay/religious members, forane presbyters, and religious superiors. Exact source phrase regressions, targeted Lean build, and positive/boundary fixture cases passed; participant identities and facts remain inputs.",
    "BASE-S4-075": "Stage 4 c. 1572 now makes the lead-in's conditional requirement for testimonial letters explicit alongside all four credibility-review factors. Source-context, targeted Lean build, and Book VII inventory regressions passed; the judge's factual assessment remains an input.",
    "BASE-S4-046": "Stage 7 c. 1405 §1, 1° now gates the papal reservation on the explicit c. 1401 ecclesiastical-domain scope and represents outside-domain cases separately. Source-context checks, targeted Lean build, and outside/inside-scope fixture cases passed; jurisdictional application remains uncertified.",
    "BASE-S4-036": "Stage 7 c. 1405 §1, 2° now gates the papal reservation on the explicit c. 1401 ecclesiastical-domain scope and represents outside-domain cases separately. Source-context checks, targeted Lean build, and outside/inside-scope fixture cases passed; jurisdictional application remains uncertified.",
    "BASE-S4-011": "Stage 4 c. 528 §2 now maps the full documented pastoral list: devout sacramental life, frequent Eucharist and penance, family prayer, active liturgical participation, moderation under the diocesan bishop, and vigilance against abuses. Targeted Book II build, source-mapping regression, and boundary fixture passed; applicability remains uncertified.",
    "BASE-S4-111": "Stage 4 c. 951 §1 now represents application to offered intentions, the one-stipend rule with Nativity exception, Ordinary-prescribed destinations for remaining stipends, and extrinsic-title remuneration. Targeted Book IV build, source regression, and boundary fixture passed; the source-first moral/administrative review remains deferred.",
    "BASE-S4-117": "Stage 4 c. 1031 §1 now includes the completed-23-years threshold before diaconate admission for candidates destined to presbyterate, with numeric 22/23 boundary theorems and targeted Book IV build, fixture, and inventory regression passed. Applicability remains uncertified.",
    "BASE-S4-060": "Stage 4 c. 771 §1 trigger now uses life condition plus insufficient or absent ordinary pastoral care; wrong poor-or-marginalized proxy removed, and p1 no longer links the p2 model.",
    "BASE-S4-112": "Stage 4 c. 869 §2 conditional-action direction corrected; targeted Lean build and inventory regression passed.",
    "BASE-S4-135": "Original 1983 c. 1392 mapped to prohibited clerical/religious commerce; revised 2021 abandonment model remains on its revised witness. Targeted build, source mapping test, and case fixture passed.",
    "BASE-S4-150": "Original 1983 c. 1388 seal provisions mapped to version-specific direct/indirect seal and secrecy models; revised 2021 ordination model remains separate. Targeted build, source mapping test, and case fixture passed.",
    "BASE-S7-020": "Stage 7 c.535/c.1133 marriage-register bridge now separates the baptismal-status subject and recorded event from the secret-marriage party and event; the combined route requires explicit person and marriage-event equalities.",
    "BASE-S7-029": "Stage 7 c.325/c.1301 pious-goods bridge now separates each canon's Ordinary and disposition identifiers; combined oversight/execution theorems require explicit Ordinary and disposition equalities.",
    "BASE-S7-056": "Stage 7 c.1363/c.1651 execution bridge now separates each canon's execution-decree and judgment identifiers; composition requires explicit decree and judgment equalities.",
    "BASE-S7-060": "Stage 7 c.1054/c.535 ordination-record bridge now separates each canon's subject, event, and baptismal-parish identifiers; composition requires all three equalities.",
    "BASE-S7-061": "Stage 7 c.1720/c.1321 penal bridge now separates each canon's offender and offense identifiers; the cross-canon results require explicit identity equalities and preserve factual/legal limits.",
}

PATCH_STATUS = "targeted_patch_verified_pending_full_reaudit"

REASSESSMENT_OVERRIDES = {
    "BASE-S5-036": {
        "root_cause_class": "exact_1983_latin_witness_recovered_and_span_hash_verified",
        "root_cause_summary": "The baseline record lacked an exact c. 1398 Latin span. The current Stage 5 record now recovers and verifies the clause span against the locked 1983 AAS PDF OCR; English translation and law-in-force conclusions remain unavailable.",
        "remediation_disposition": "recover_exact_latin_span_and_reaudit_source_scope",
        "disposition_status": "targeted_patch_verified_pending_full_reaudit",
        "remediation_evidence": "Current `review/stage5/progress.json` records exact_clause_span_verified_in_locked_pdf_ocr for CIC:1398:main@1983-aas-85cd71a9fcf1 with the locked AAS source hash, clause hash, and source coordinates. `tests/test_stage5_applicability_review.py::test_original_1983_aas_clause_span_is_checked_against_locked_pdf_ocr` checks the witness. English translation is unavailable; no law-in-force conclusion is made.",
    },
    "BASE-S5-042": {
        "root_cause_class": "exact_amendment_latin_witness_recovered_and_span_hash_verified",
        "root_cause_summary": "The baseline record lacked an exact c. 1308 §3 amendment span. The current Stage 5 record recovers and hash-verifies its registered Latin source slice; translation alignment and legislative applicability remain unresolved.",
        "remediation_disposition": "recover_exact_registered_latin_span_and_preserve_applicability_uncertainty",
        "disposition_status": "targeted_patch_verified_pending_full_reaudit",
        "remediation_evidence": "Current `review/stage5/progress.json` records exact_clause_span_recovered_from_registered_witness for CIC:1308:p3@CIC:1308:whole:competentias_2022, including exact source URL, file hash, slice hash, and coordinates. This closes the sampled source-span evidence gap only; no translation or law-in-force conclusion is made.",
    },
    "BASE-S5-066": {
        "root_cause_class": "exact_amendment_latin_witness_recovered_and_span_hash_verified",
        "root_cause_summary": "The baseline record lacked an exact c. 112 amendment span. The current Stage 5 record recovers and hash-verifies its registered Latin source slices; English translation and earlier legislative history remain unresolved.",
        "remediation_disposition": "recover_exact_registered_latin_span_and_preserve_applicability_uncertainty",
        "disposition_status": "targeted_patch_verified_pending_full_reaudit",
        "remediation_evidence": "Current `review/stage5/progress.json` records exact_clause_span_recovered_from_registered_witness for CIC:112:main@CIC:112:whole:de_concordia_2016 with source URL, file hash, per-slice hashes, and coordinates. The English translation is unavailable and the earlier version history is incomplete; no law-in-force conclusion is made.",
    },
    "BASE-S5-034": {
        "root_cause_class": "registered_amendment_translation_pairing_corrected_and_hash_checked",
        "root_cause_summary": "The baseline paired registered Latin c.1685 with the unrelated c.1687 archive translation. The current amendment registry pairs each with its c.1685 English witness and verifies its text hash.",
        "remediation_disposition": "use_version_bound_english_witness_and_retain_history_uncertainty",
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "`data/processed/provision_versions.json` records the registered c.1685 Latin witness `mitis_iudex_2015_la` and English witness `mitis_iudex_2015` for `CIC:1685:whole:mitis_iudex_2015`, with an exact English text hash and source slices. `tests/test_stage5_applicability_review.py::test_registered_canon_1685_uses_the_canon_1685_english_witness` verifies the witness identity and hash and rejects the stale c.1687 wording. The baseline MAJOR score is retained; translation equivalence, applicability, and law-in-force status are not certified.",
    },
    "BASE-S5-054": {
        "root_cause_class": "latin_input_and_exact_clause_span_gate_verified",
        "root_cause_summary": "The baseline accepted an English fallback and page-level witness as Latin evidence. The current c.1177 §3 assessment uses Latin text and a hash-verified exact clause span; English alignment remains unreviewed and is not used as Latin evidence.",
        "remediation_disposition": "require_latin_text_and_exact_clause_span",
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "Current `review/stage5/progress.json` records `CIC:1177:p3@archive-853b93dd0ad7` with Latin text present, exact clause span and hash verified, and `mechanically_assessed=true`. Its English alignment remains marked `english_only`/`unreviewed` and is not used as Latin evidence. `tests/test_stage5_applicability_review.py::test_critical_baseline_fallback_rows_now_have_exact_latin_spans` checks this record together with generic English-fallback and page-only rejection cases. The baseline CRITICAL score is retained; translation alignment and legal applicability are not certified.",
    },
    "BASE-S5-068": {
        "root_cause_class": "latin_input_and_exact_clause_span_gate_verified",
        "root_cause_summary": "The baseline accepted an English fallback and page-level witness as Latin evidence. The current c.1183 §3 assessment uses Latin text and a hash-verified exact clause span; English alignment remains unreviewed and is not used as Latin evidence.",
        "remediation_disposition": "require_latin_text_and_exact_clause_span",
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "Current `review/stage5/progress.json` records `CIC:1183:p3@archive-853b93dd0ad7` with Latin text present, exact clause span and hash verified, and `mechanically_assessed=true`. Its English alignment remains marked `english_only`/`unreviewed` and is not used as Latin evidence. `tests/test_stage5_applicability_review.py::test_critical_baseline_fallback_rows_now_have_exact_latin_spans` checks this record together with generic English-fallback and page-only rejection cases. The baseline CRITICAL score is retained; translation alignment and legal applicability are not certified.",
    },
    "BASE-S4-074": {
        "root_cause_class": "corrupted_archive_source_replaced_with_promulgated_AAS_witness",
        "root_cause_summary": "The archived Latin HTML c.877 §2 span contains unrelated text spliced into the clause. Current coverage uses the promulgated 1983 AAS page and records the archive anomaly separately.",
        "remediation_disposition": "replace_corrupt_archive_span_and_preserve_transcription_review_limit",
        "disposition_status": "source_witness_repaired_pending_full_reaudit",
        "remediation_evidence": "Current Book IV coverage maps `CIC:877:p2@archive-85cd71a9fcf1` to the exact 1983 AAS PDF page/printed page 160 span, records the corrupt archive wording separately, and maps the current rule plus clause-specific theorems. `tests/test_stage4_book4_inventory.py::test_canon877p2_uses_promulgated_text_and_records_archive_anomaly` verifies the source boundary and mapping. Visual extraction is recorded; an independent transcription and canonical interpretation remain pending. The baseline UNRESOLVED score is preserved.",
    },
    "BASE-S4-097": {
        "root_cause_class": "registered_PDF_text_extraction_spacing_error_corrected_against_render",
        "root_cause_summary": "The registered c.1336 §3, 6° extraction inserted an internal space in `partem`. The current clause uses PyMuPDF text from the same official PDF page, checked against a rendered page.",
        "remediation_disposition": "correct_transcription_from_official_PDF_render_and_keep_independent_review_open",
        "disposition_status": "source_transcription_repaired_pending_full_reaudit",
        "remediation_evidence": "Current Book VI coverage records the prior OCR string, the corrected PyMuPDF page-text span, source/page/clause hashes, and the rendered-page collation. The visual page displays `partem habendi`; `tests/test_stage4_book6_inventory.py::test_canon1336_p3i6_uses_correct_word_from_visual_pdf_source` checks the correction and preserves the explicit limit that independent transcription and canonical review remain pending. The baseline UNRESOLVED score is preserved.",
    },
    "BASE-S4-087": {
        "root_cause_class": "incomplete_1983_translation_marked_unavailable",
        "root_cause_summary": "The historical c.1355 §2 Latin witness has no complete paired English translation in the source inventory; current coverage leaves English text unset.",
        "remediation_disposition": "keep_historical_latin_witness_separate_from_incomplete_english",
        "disposition_status": "translation_pairing_corrected_pending_full_reaudit",
        "remediation_evidence": "Current Book VI coverage retains the exact 1983 AAS Latin witness for `CIC:1355:p2@1983-aas-85cd71a9fcf1`, with `english_text=null`, `translation_witness=null`, and `english_language_status=translation_unavailable`. `tests/test_stage4_book6_inventory.py::test_original_1983_clauses_rebuild_from_pinned_aas_ocr` checks that no English text is attached to the historical AAS rows. The baseline MINOR score and penal-law review limit remain.",
    },
    "BASE-S4-103": {
        "root_cause_class": "earlier_archive_translation_separated_from_versioned_2015_translation",
        "root_cause_summary": "The archived c.1686 English wording does not match the current Latin clause. Current coverage suppresses the archive translation and keeps the registered 2015 witness separately versioned.",
        "remediation_disposition": "retain_only_version_matched_translation",
        "disposition_status": "translation_pairing_corrected_pending_full_reaudit",
        "remediation_evidence": "Current Book VII coverage marks the archive English as earlier wording, sets its `english_text` and `translation_witness` to null, and links the separate registered 2015 translation version. `tests/test_stage4_book7_inventory.py::test_archive_english_that_reflects_earlier_mitis_iudex_wording_is_not_paired` checks this for c.1686. The baseline MINOR score is retained; historical/current applicability is not certified.",
    },
    "BASE-S4-124": {
        "root_cause_class": "unpaired_English_translation_not_used_for_registered_Latin_amendment",
        "root_cause_summary": "The 2020 c.579 Latin amendment has no English witness paired in the registered version record; current coverage leaves English text unset.",
        "remediation_disposition": "retain_registered_Latin_and_do_not_supply_unverified_translation",
        "disposition_status": "translation_pairing_corrected_pending_full_reaudit",
        "remediation_evidence": "Current Book II coverage records the exact registered Latin c.579 witness and no English text or translation witness. The amendment registry contains the versioned Latin slice and does not fabricate an English counterpart. The baseline MINOR score is retained; no assertion is made that no English translation exists elsewhere, and law-in-force status remains uncertified.",
    },
    "BASE-S4-127": {
        "root_cause_class": "earlier_archive_translation_separated_from_versioned_2015_translation",
        "root_cause_summary": "The archived c.1681 English wording is not aligned to the current Latin clause. Current coverage suppresses it and keeps the registered 2015 translation separately versioned.",
        "remediation_disposition": "retain_only_version_matched_translation",
        "disposition_status": "translation_pairing_corrected_pending_full_reaudit",
        "remediation_evidence": "Current Book VII coverage marks the archive English as earlier wording, sets its `english_text` and `translation_witness` to null, and links the separate registered 2015 translation version. `tests/test_stage4_book7_inventory.py::test_archive_english_that_reflects_earlier_mitis_iudex_wording_is_not_paired` checks this for c.1681. The baseline MINOR score is retained; historical/current applicability is not certified.",
    },
    "BASE-S4-133": {
        "root_cause_class": "historical_1983_latin_only_witness_explicitly_separated",
        "root_cause_summary": "The original 1983 c.1384 AAS witness is retained as Latin-only; a different English passage is not attached as its translation.",
        "remediation_disposition": "preserve_Latin_witness_and_translation_unavailable_status",
        "disposition_status": "translation_pairing_corrected_pending_full_reaudit",
        "remediation_evidence": "Current Book VI coverage records exact AAS Latin and sets `english_text=null`, `translation_witness=null`, and `english_language_status=translation_unavailable` for `CIC:1384:main@1983-aas-85cd71a9fcf1`. The Book VI inventory regression checks that historical AAS rows have no attached English text. The baseline UNRESOLVED score is retained; penal-law interpretation remains unresolved.",
    },
    "BASE-S4-134": {
        "root_cause_class": "incomplete_1983_translation_marked_unavailable",
        "root_cause_summary": "The 1983 c.1325 Latin witness is not paired with the incomplete English wording in current coverage.",
        "remediation_disposition": "keep_historical_Latin_witness_separate_from_incomplete_English",
        "disposition_status": "translation_pairing_corrected_pending_full_reaudit",
        "remediation_evidence": "Current Book VI coverage retains the exact AAS Latin witness for `CIC:1325:main@1983-aas-85cd71a9fcf1` with no English text or translation witness and `english_language_status=translation_unavailable`. `tests/test_stage4_book6_inventory.py::test_original_1983_clauses_rebuild_from_pinned_aas_ocr` checks the Latin-only status. The baseline MINOR score is retained; no replacement translation is invented.",
    },
    "BASE-S4-138": {
        "root_cause_class": "historical_1983_latin_only_witness_explicitly_separated",
        "root_cause_summary": "The original 1983 c.1321 AAS witness is retained as Latin-only; a later/different English formulation is not attached as its translation.",
        "remediation_disposition": "preserve_Latin_witness_and_translation_unavailable_status",
        "disposition_status": "translation_pairing_corrected_pending_full_reaudit",
        "remediation_evidence": "Current Book VI coverage records exact AAS Latin and sets `english_text=null`, `translation_witness=null`, and `english_language_status=translation_unavailable` for `CIC:1321:p1@1983-aas-85cd71a9fcf1`. The Book VI inventory regression checks that historical AAS rows have no attached English text. The baseline UNRESOLVED score is retained; penal-law interpretation and law-in-force status are not certified.",
    },
    "BASE-S4-142": {
        "root_cause_class": "historical_1983_latin_only_witness_explicitly_separated",
        "root_cause_summary": "The original 1983 c.1368 AAS witness is retained as Latin-only; an English passage about a different offense is not attached as its translation.",
        "remediation_disposition": "preserve_Latin_witness_and_translation_unavailable_status",
        "disposition_status": "translation_pairing_corrected_pending_full_reaudit",
        "remediation_evidence": "Current Book VI coverage records exact AAS Latin and sets `english_text=null`, `translation_witness=null`, and `english_language_status=translation_unavailable` for `CIC:1368:main@1983-aas-85cd71a9fcf1`. The Book VI inventory regression checks that historical AAS rows have no attached English text. The baseline UNRESOLVED score is retained; penal-law interpretation remains unresolved.",
    },
    "BASE-S4-009": {
        "root_cause_class": "baseline_semantic_finding_not_confirmed_current_formula_matches_source",
        "root_cause_summary": "The exact c. 643 §1, 3° clause states an exception under c. 684. The current predicate makes the bond/incorporation bar conditional on absence of that exception, and the source theorem covers the boundary.",
        "remediation_disposition": "source_reviewed_exact_condition_and_exception_already_formalized",
        "disposition_status": "source_reassessment_no_semantic_patch_required_pending_full_reaudit",
        "remediation_evidence": "Pinned Latin text and current Stage 4 predicate/theorem rechecked. `InvalidAdmissionByCanon643p1` includes the bond/incorporation condition only with `¬ transferExceptionUnderCanon684`; the c.643p1i3 theorem and fixture preserve the c.684 boundary. Book II inventory regression added exact source phrase and predicate checks. Baseline MAJOR score is retained; no semantic patch was needed.",
    },
    "BASE-S4-029": {
        "root_cause_class": "baseline_semantic_finding_not_confirmed_current_formula_matches_source",
        "root_cause_summary": "The exact c. 481 §1 clause lists expiration, effective resignation, removal intimated to the vicar, and vacancy of the episcopal see subject to cc. 406 and 409. The current predicate represents these triggers and limits the exception to the vacancy trigger.",
        "remediation_disposition": "source_reviewed_exact_conditions_and_vacancy_exception_already_formalized",
        "disposition_status": "source_reassessment_no_semantic_patch_required_pending_full_reaudit",
        "remediation_evidence": "Pinned Latin text and current Stage 4 predicate/theorem rechecked. `VicarCessationByCanon481p1` includes mandate expiration, effective resignation, removal notified to the vicar, and see vacancy only when the c.406/409 exception does not apply. The theorem and fixture cover the exception boundary. Book II inventory regression added exact source phrase and predicate checks. Baseline MAJOR score is retained; no semantic patch was needed.",
    },
    "BASE-S4-043": {
        "root_cause_class": "baseline_semantic_finding_not_confirmed_current_formula_matches_source",
        "root_cause_summary": "The exact c. 563 clause gives the local Ordinary removal authority for just cause and prudent judgment, while preserving c. 682 §2. The current predicate and direct theorems express those conditions.",
        "remediation_disposition": "source_reviewed_authority_conditions_and_cross_canon_safeguard_already_formalized",
        "disposition_status": "source_reassessment_no_semantic_patch_required_pending_full_reaudit",
        "remediation_evidence": "Pinned Latin text and current Stage 4 predicate/theorems rechecked. `RectorRemovalByCanon563` ties removal to local-Ordinary action, just cause, and prudent judgment, and separately requires the c.682 §2 safeguard when applicable. Book II inventory regression added exact source phrase and predicate checks. Baseline MAJOR score is retained; no semantic patch was needed.",
    },
    "BASE-S4-013": {
        "root_cause_class": "baseline_semantic_finding_not_confirmed_source_link_gap_repaired",
        "root_cause_summary": "The exact c. 951 §2 source says a priest concelebrating a second Mass on the same day cannot receive a stipend for it under any title; the existing source predicate already expresses that condition. The baseline's claim that additional exceptions were omitted is not substantiated by this clause. Its referenced direct theorem was absent from the frozen Eucharist module.",
        "remediation_disposition": "repair_direct_source_theorem_link_and_reaudit_semantic_claim",
        "disposition_status": "source_reassessment_no_semantic_patch_required_pending_full_reaudit",
        "remediation_evidence": "Pinned Latin clause hash/span rechecked; predicate trigger and no-stipend consequence match the clause; added direct source-module theorem and exact-source regression. Unusual liturgical scheduling and law-in-force status remain unresolved.",
    },
    "BASE-S4-071": {
        "root_cause_class": "source_requirement_omission_repaired",
        "root_cause_summary": "The source fragment omitted its surrounding requirement that the titular bishop exercise a special function entrusted by the Apostolic See or Episcopal Conference within the territory; the earlier formalization accepted the titular-bishop call field without those source qualifiers.",
        "remediation_disposition": "add_source_qualifiers_and_boundary_regressions",
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "The exact pinned c.443 §1, 3° clause and containing canon span are hash-verified in research/remediation/fragment-context-review.json. The formal rule now requires both specialFunctionEntrustedByApostolicSeeOrConference and specialFunctionExercisedInTerritory before deriving specialFunctionTitularBishopCalled and deliberativeVotesGrantedToListedBishops. The source-omission fixture tests the positive case and rejects the outside-territory case; targeted RegionalAndDiocesanCouncils build and Book II inventory/source regression passed. Baseline UNRESOLVED score is preserved; no legal interpretation or law-in-force certification is made."
    },
    "BASE-S4-079": {
        "root_cause_class": "source_instruction_content_omission_repaired",
        "root_cause_summary": "The prior c.1125 §1, 3° model omitted the instruction about the ends of marriage and the source qualification that neither contracting party is to exclude the ends and essential properties.",
        "remediation_disposition": "represent_full_instruction_content_without_asserting_party_conduct",
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "The exact pinned Latin clause is hash-verified in research/remediation/fragment-context-review.json. MarriageFollowupDiscipline now records `bothPartiesInstructedAboutEndsAndEssentialPropertiesNotToBeExcluded`; the mixed-marriage license rule and direct source theorem use that full content, and BookIVSubstantive has a missing-content boundary theorem. `tests/fixtures/stage4_source_omission_cases.lean` and `tests/test_stage4_book4_inventory.py` cover it. Baseline UNRESOLVED score is preserved; no claim is made about actual party exclusion, validity, nullity, interpretation beyond the source phrase, or law in force."
    },
    "BASE-S4-136": {
        "root_cause_class": "historical_remission_authority_alternative_omission_repaired",
        "root_cause_summary": "The original c.1355 §1, 1° rule represented the Ordinary who promoted the judicial process but omitted the separate Ordinary who imposed or declared the penalty by decree personally or through another.",
        "remediation_disposition": "add_version_scoped_decree_authority_route_and_boundary_regression",
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "The exact 1983 AAS c.1355 §1, 1° span is source-hash verified in the Book VI inventory. `OriginalLawRemissionRoleByCanon1355` and the separate revised `RemissionAuthorityRoleByCanon1355` now distinguish `decreeImposingOrdinary` from `promotingOrdinary`; both have a dedicated decree-route theorem and preserve the promoter-specific route. The source-omission fixture and `tests/test_stage4_book6_inventory.py` cover both version records. The baseline UNRESOLVED score is preserved; no conclusion is made about current law or case-specific authority."
    },
    "BASE-S4-001": {
        "root_cause_class": "source_selection_and_participation_conditions_omission_repaired",
        "root_cause_summary": "The c.463 §1 formalization represented a partial list of required members but omitted the selection authorities and fallback conditions for several member classes and the lead-in participation duty.",
        "remediation_disposition": "model_required_members_selection_routes_and_participation_duty",
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "The exact c.463 §1 full source span is hash-verified in research/remediation/fragment-context-review.json. SynodRequiredParticipantsByCanon463p1 now includes the aggregate obligation to participate, pastoral-council election with the bishop's method/number determination or the no-council bishop fallback, forane presbyter selection by all who have care of souls, substitute presbyter selection, and the bishop-set number/method for religious superiors. Source-mapping tests check the Latin phrases; fixtures test council/no-council boundaries. Baseline UNRESOLVED score is preserved; person identity/facts and law-in-force status are not certified."
    },
    "BASE-S4-075": {
        "root_cause_class": "conditional_testimonial_evidence_requirement_omission_repaired",
        "root_cause_summary": "The c.1572 credibility review represented four evaluation factors but omitted the lead-in condition to require testimonial letters when needed.",
        "remediation_disposition": "add_conditional_letters_gate_without_deciding_when_needed",
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "The exact c.1572 canon context is hash-verified in research/remediation/fragment-context-review.json. WitnessCredibilityFactors now separates testimonialLettersNeeded and testimonialLettersObtained, and credibilityAssessmentComplete requires the latter only when the former is true while retaining all four factors. `tests/test_stage4_book7_inventory.py` checks the source context and model mapping. Baseline UNRESOLVED score is preserved; whether letters are needed remains a factual/judicial input."
    },
    "BASE-S4-046": {
        "root_cause_class": "canon1401_jurisdictional_scope_gate_omission_repaired",
        "root_cause_summary": "The c.1405 §1 reservation model did not represent its express limitation to cases described in c.1401, allowing papal reservation to follow from party status alone.",
        "remediation_disposition": "add_canon1401_scope_input_and_outside_domain_result",
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "The locked c.1405 source context and source hash are recorded in research/remediation/fragment-context-review.json. ReservedCase now requires caseFallsWithinCanon1401EcclesiasticalDomain; the solver-level forum result distinguishes outside-domain cases and all c.1405 reservation theorems require or derive the scope gate. `tests/fixtures/canon1405_scope_boundary.lean` checks outside and in-scope cases. Baseline UNRESOLVED score is preserved; no case-specific jurisdiction or law-in-force conclusion is certified."
    },
    "BASE-S4-036": {
        "root_cause_class": "canon1401_jurisdictional_scope_gate_omission_repaired",
        "root_cause_summary": "The c.1405 §1 reservation model did not represent its express limitation to cases described in c.1401, allowing papal reservation to follow from party status alone.",
        "remediation_disposition": "add_canon1401_scope_input_and_outside_domain_result",
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "The locked c.1405 source context and source hash are recorded in research/remediation/fragment-context-review.json. ReservedCase now requires caseFallsWithinCanon1401EcclesiasticalDomain; the solver-level forum result distinguishes outside-domain cases and all c.1405 reservation theorems require or derive the scope gate. `tests/fixtures/canon1405_scope_boundary.lean` checks outside and in-scope cases. Baseline UNRESOLVED score is preserved; no case-specific jurisdiction or law-in-force conclusion is certified."
    }
}

SYSTEMATIC_REASSESSMENT_OVERRIDES = {
    "ST4-028": {
        "disposition_status": "current_declaration_provenance_verified_pending_full_reaudit",
        "remediation_evidence": "The immutable baseline found 37 absent declaration mentions across 33 sample rows in their primary modules. Current Book IV/V coverage maps all 33 rows to clause-specific compiled theorems and now records each declaration's defining module; the regression verified every mapped theorem exists at its recorded path. Forty-three theorem references are in supporting substantive modules rather than the primary model module. Full audit re-evaluation remains pending.",
    },
    "ST7-001": {
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "Stage 7 registry generation now checks each integration declaration in its recorded Lean file and namespace, validates declaration kind and named rule endpoints, and withholds integrated status on failure. All 126 integrated registry rows passed the exact endpoint gate; 6 focused registry tests and the full 1,986-job Lake build passed. Full independent re-audit remains pending.",
    },
    "ST7-002": {
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "The c.325/c.1301 bridge now carries separate Ordinary and disposition IDs and requires explicit equality premises in both joint theorems; the positive case uses matching IDs. The touched module built, the Stage 7 registry tests passed, and full re-audit remains pending.",
    },
    "ST7-003": {
        "disposition_status": PATCH_STATUS,
        "remediation_evidence": "Sampled c.535/c.1133, c.1054/c.535, c.1363/c.1651, and c.1720/c.1321 bridges now use separate side-specific person/event/parish/decree/judgment/offender/offense IDs and require explicit equality premises for the relevant composition. The related c.1728/c.1342 bridge now also requires equality of separate penal-proceeding event IDs. The sampled modules built, six Stage 7 registry tests and the full 1,986-job Lake build passed; full re-audit remains pending.",
    }
}

ADDITIONAL_SYSTEMATIC_FINDINGS = [{
    "stage": 4,
    "finding_id": "REMED-ST4-1983-NUMBERING-1386-1387",
    "severity": "MAJOR",
    "title": "Historical 1983 Book VI numbering maps to revised-code subject matter",
    "affected_sample_rows": 2,
    "additional_non_sampled_rows": 3,
    "baseline_finding_ids": ["ST4-002", "ST4-003"],
    "scope": ["CIC:1386:main@1983-aas-85cd71a9fcf1",
              "CIC:1387:main@1983-aas-85cd71a9fcf1",
              "CIC:1388:p1@1983-aas-85cd71a9fcf1",
              "CIC:1388:p2@1983-aas-85cd71a9fcf1",
              "CIC:1392:main@1983-aas-85cd71a9fcf1"],
    "evidence": "Pinned 1983 AAS clause hashes, source-specific models and theorem mappings, Book VI coverage regeneration, and Lean boundary fixture; transcription and qualified penal-law review remain pending.",
    "disposition_status": PATCH_STATUS,
}]


def read(name: str):
    return json.loads((BASE / name).read_text(encoding="utf-8-sig"))


def unresolved_root(stage: int, status: str | None, record: dict) -> tuple[str, str]:
    if stage == 4:
        mapping = {
            "source_reviewed_fragment_requires_context": (
                "source_fragment_context_missing",
                "Pinned clause is a heading/list fragment or lacks the neighboring source text needed to assess its logical scope.",
            ),
            "source_reviewed_deferred_qualified_review": (
                "qualified_canonical_interpretation_deferred",
                "Source-first record explicitly defers a difficult interpretation under repository policy; do not infer a legal reading from the Lean proof.",
            ),
            "source_reviewed_historical_version_only": (
                "historical_version_applicability_unresolved",
                "The sampled witness is historical and current-version applicability is not established by this row.",
            ),
            "source_reviewed_source_anomaly_pending_source_check": (
                "source_capture_anomaly",
                "Pinned source capture contains an extraction/source anomaly that requires comparison with the authoritative witness.",
            ),
            "source_reviewed_translation_unavailable_deferred_qualified_review": (
                "translation_unavailable_and_interpretation_deferred",
                "No usable English witness is recorded and the independent review also defers qualified interpretation.",
            ),
            "source_reviewed_translation_unavailable_fragment": (
                "translation_unavailable_and_fragmentary_context",
                "The sampled clause is fragmentary and its English translation is unavailable; assess the Latin in sufficient context.",
            ),
            "source_reviewed_source_pair_mismatch": (
                "source_translation_pair_mismatch",
                "Paired source texts do not identify the same provision/version; Latin-side assessment must remain separate from translation claims.",
            ),
            "source_reviewed_translation_incomplete": (
                "translation_incomplete",
                "Translation evidence is incomplete; this is not a source-semantic pass.",
            ),
            "source_reviewed_translation_mismatch": (
                "translation_mismatch",
                "Paired translation differs from the Latin witness; the translation relation needs resolution.",
            ),
        }
        if status in mapping:
            return mapping[status]
        if not record.get("source_witness"):
            return "exact_source_witness_unavailable", "The sample record lacks a source witness sufficient to establish the exact clause/version."
    if stage == 5:
        if not record.get("latin_source_span"):
            return "exact_latin_span_missing", "No exact Latin clause span is present in the sampled record; source/version semantics remain unresolved."
        return "applicability_evidence_incomplete", "One or more legislative-history or applicability gates remain explicitly unresolved."
    return "audit_evidence_incomplete", "The baseline audit lacks evidence to certify the sampled claim; retain the unresolved status."


def root_for_issue(stage: int, finding_ids: list[str], record: dict) -> tuple[str, str, str]:
    fid = finding_ids[0] if finding_ids else ""
    if fid == "ST4-001":
        return "deontic_direction_or_implication_reversal", "The source states a restriction/necessary condition, while the formal rule turns the condition into an action implication.", "repair_rule_and_directional_regression"
    if fid in {"ST4-002", "ST4-003"}:
        return "historical_version_misbinding", "A 1983 AAS provision is mapped to a rule for a different offense used by revised Book VI.", "separate_versioned_definitions_and_mappings"
    if fid.startswith("ST4-") and fid[5:].isdigit() and 4 <= int(fid[5:]) <= 24:
        return "source_requirement_omission_or_narrowing", record.get("assessment", "A source condition, qualification, exception, or actor is omitted or narrowed."), "repair_formula_and_add_boundary_regressions"
    if fid == "ST4-025" or fid == "ST4-026" or fid == "ST4-027":
        return "source_translation_pair_mismatch", record.get("assessment", "Implementation follows Latin while the paired English witness is not the same provision/version."), "repair_or_mark_translation_unavailable"
    if fid == "ST4-028":
        return "stale_source_to_declaration_link", "The frozen coverage witness names one or more declarations absent from the frozen module export.", "regenerate_source_links_and_validate_declarations"
    if fid == "ST4-029":
        return "translation_metadata_incomplete_or_mismatched", record.get("assessment", "The translation record is incomplete or mismatched."), "repair_language_alignment_metadata"
    if fid == "ST5-001":
        return "language_and_exact_span_provenance_gate", "English fallback populates the Latin screening input and page-level witness presence is treated as an exact Latin span.", "fail_closed_latin_span_gate_and_regenerate"
    if fid == "ST5-002":
        return "amendment_translation_identity_mismatch", "Registered Latin c.1685 is paired with English c.1687 wording.", "repair_pairing_or_mark_translation_unavailable"
    if fid == "ST5-003":
        return "overstated_review_or_integration_status", "Saved Stage 5 metadata appears to exceed its stated evidence/role boundary.", "correct_status_and_guard_with_test"
    if fid == "ST7-001":
        return "unresolved_integration_endpoint", "A row labeled integrated lacks an exact declared theorem or endpoint.", "keep_nonintegrated_or_repair_exact_theorem_link"
    if fid in {"ST7-002", "ST7-003"}:
        return "case_identity_not_consumed_by_predicate", "Descriptive identity fields are present but the bridge predicates consume Boolean scenario fields rather than checking identity equality.", "make_identity_equality_a_premise_or_label_scenario_scope"
    if fid.startswith("ST8-") or fid == "E2E-001":
        return "stage7_to_stage8_execution_handoff_missing", "Stage 7 registry metadata is not compiled as executable, proof-backed solver constraints.", "implement_typed_proof_backed_handoff_with_abstention"
    status = record.get("source_first_review_status")
    code, summary = unresolved_root(stage, status, record)
    return code, summary, "investigate_individually_and_preserve_unresolved_until_evidence_suffices"


def main():
    files = {
        4: "stage4-results.json",
        5: "stage5-results.json",
        7: "stage7-results.json",
        8: "stage8-results.json",
    }
    rows = []
    batches = Counter()
    for stage, name in files.items():
        result = read(name)
        for position, record in enumerate(result["records"], start=1):
            finding_ids = record.get("finding_ids", [])
            category, summary, remediation = root_for_issue(stage, finding_ids, record)
            if record.get("score") == "UNRESOLVED":
                category, summary = unresolved_root(stage, record.get("source_first_review_status"), record)
                remediation = "investigate_individually_and_preserve_unresolved_until_evidence_suffices"
            elif record.get("score") == "PASS":
                category = "no_issue_recorded_in_baseline_sample"
                summary = "Baseline sample recorded no defect within its narrow evidence scope; this is not general correctness certification."
                remediation = "retain_as_regression_case_and_reaudit_after_repairs"
                if stage == 8:
                    remediation = "recertify_against_current_lean_exports_after_upstream_repairs"
            batch = f"S{stage}-B{(position - 1) // 25 + 1:02d}"
            batches[batch] += 1
            rows.append({
                "registry_id": f"BASE-S{stage}-{position:03d}",
                "stage": stage,
                "category": record.get("category"),
                "sample_id": record.get("audit_id"),
                "book": record.get("book"),
                "canon": record.get("canon", record.get("source_canon")),
                "provision": record.get("provision", record.get("source_rule")),
                "baseline_score": record.get("score"),
                "finding_ids": finding_ids,
                "root_cause_class": category,
                "root_cause_summary": summary,
                "remediation_disposition": remediation,
                "baseline_source_status": record.get("source_first_review_status", record.get("alignment_status", record.get("status"))),
                "baseline_evidence": record.get("assessment"),
                "source_witness": record.get("source_witness"),
                "source_version": record.get("version_track"),
                "module_or_declaration": record.get("frozen_lean_module", record.get("declaration")),
                "linked_declarations": record.get("declaration_checks", record.get("integrating_theorems", [])),
                "batch": batch,
                "disposition_status": "baseline_pass_needs_regression" if record.get("score") == "PASS" else "open",
            })

    catalog = []
    seen = set()
    for stage, name in files.items():
        result = read(name)
        for item in result.get("systematic_findings", []):
            fid = item["finding_id"]
            if fid not in seen:
                seen.add(fid)
                catalog.append({"stage": stage, **item, "disposition_status": "open"})
    end = read("end-to-end-results.json")
    catalog.append({"stage": "E2E", **end["finding"], "disposition_status": "open"})
    for e2e_index, rec in enumerate(end.get("records", []), start=1):
        rows.append({
            "registry_id": f"BASE-E2E-{rec['scenario_id']}",
            "stage": "E2E",
            "category": "original_end_to_end",
            "sample_id": rec["scenario_id"],
            "book": None,
            "canon": rec.get("canons"),
            "provision": None,
            "baseline_score": "BLOCKED_AT_STAGE7_TO_STAGE8_HANDOFF",
            "finding_ids": ["E2E-001"],
            "root_cause_class": "stage7_to_stage8_execution_handoff_missing",
            "root_cause_summary": "The scenario cannot execute a composed cross-canon solver rule because the Stage 7 registry adapter imports zero rules.",
            "remediation_disposition": "rerun_original_scenario_after_proof_backed_handoff",
            "baseline_source_status": rec.get("integration_status"),
            "baseline_evidence": rec.get("failure_origin"),
            "source_witness": None,
            "source_version": None,
            "module_or_declaration": rec.get("theorems"),
            "linked_declarations": rec.get("theorems"),
            "batch": f"E2E-B{(e2e_index - 1) // 25 + 1:02d}",
            "disposition_status": "open",
        })
    for row in rows:
        evidence = REMEDIATION_OVERRIDES.get(row["registry_id"])
        if evidence:
            row["disposition_status"] = PATCH_STATUS
            row["remediation_evidence"] = evidence
        reassessment = REASSESSMENT_OVERRIDES.get(row["registry_id"])
        if reassessment:
            row.update(reassessment)
    fragment_review_path = OUT / "fragment-context-review.json"
    if fragment_review_path.exists():
        fragment_review = json.loads(fragment_review_path.read_text(encoding="utf-8"))
        fragment_by_id = {record["stable_id"]: record for record in fragment_review["records"]}
        for row in rows:
            fragment = fragment_by_id.get(row.get("sample_id"))
            if fragment:
                row["source_context_evidence_ref"] = "research/remediation/fragment-context-review.json"
                row["source_context_evidence_status"] = fragment["source_context_evidence_status"]
                row["source_context_sha256"] = fragment["context_sha256"]
                if row.get("root_cause_class") == "source_fragment_context_missing":
                    row["root_cause_class"] = "source_context_recovered_pending_individual_semantic_review"
                    row["root_cause_summary"] = "The locked source clause and its parent canon/local context are now hash-verified; the unresolved baseline semantic assessment still requires individual source-to-formalization review."
                    row["remediation_disposition"] = "review_recovered_source_context_against_current_formalization"
                    row["disposition_status"] = "source_context_recovered_pending_individual_semantic_review"
    catalog.extend(item for item in ADDITIONAL_SYSTEMATIC_FINDINGS
                   if item["finding_id"] not in {entry["finding_id"] for entry in catalog})
    for finding in catalog:
        reassessment = SYSTEMATIC_REASSESSMENT_OVERRIDES.get(finding.get("finding_id"))
        if reassessment:
            finding.update(reassessment)
    bundle = {
        "schema_version": 1,
        "baseline_audit_commit": "53c56088295e2920cd000ef4103185d14175d7bb",
        "baseline_path": "research/spot-check/",
        "immutable_baseline": True,
        "items": rows,
        "systematic_findings": catalog,
        "counts": {
            "sample_items": sum(len(read(n)["records"]) for n in files.values()),
            "all_items_including_original_e2e": len(rows),
            "by_stage_score": {
                str(stage): dict(Counter(r["baseline_score"] for r in rows if r["stage"] == stage))
                for stage in [4, 5, 7, 8]
            },
            "stage4_random_unresolved": sum(r["stage"] == 4 and r["category"] == "random" and r["baseline_score"] == "UNRESOLVED" for r in rows),
            "original_e2e_scenarios": len(end.get("records", [])),
        },
        "batch_sizes": dict(batches),
    }
    (OUT / "registry.json").write_text(json.dumps(bundle, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    with (OUT / "registry.csv").open("w", newline="", encoding="utf-8-sig") as f:
        fields = ["registry_id", "stage", "category", "sample_id", "book", "canon", "provision", "baseline_score", "finding_ids", "root_cause_class", "root_cause_summary", "baseline_evidence", "remediation_disposition", "remediation_evidence", "baseline_source_status", "module_or_declaration", "batch", "disposition_status"]
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        for row in rows:
            row = {**row, "finding_ids": ";".join(row.get("finding_ids", [])), "module_or_declaration": json.dumps(row.get("module_or_declaration"), ensure_ascii=False)}
            writer.writerow({key: row.get(key) for key in fields})
    print(json.dumps({"counts": bundle["counts"], "systematic_finding_count": len(catalog), "registry_items": len(rows)}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
