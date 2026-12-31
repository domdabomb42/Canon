"""Extract historical Book VI witnesses from the promulgated 1983 AAS PDF.

The Vatican's live Code HTML contains the revised Book VI. Its pinned bytes
cannot serve as the 1983 source. This extractor records OCR-derived clause
identities and byte/page anchors without claiming visual transcription review.
"""
from __future__ import annotations

import bisect
import hashlib
import json
import re
from pathlib import Path

import pymupdf

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "data/editions/book6_1983_aas.pdf"
SOURCE_URL = "https://www.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf"
SOURCE_SHA256 = "85cd71a9fcf1086ec348e345201f2541cb47289ce5e7ff4a63b9da0b8a2543e3"
OUT = ROOT / "review/stage4/book6-1983-source-witnesses.json"
PAGE_RANGE = range(257, 273)  # zero based PDF pages, AAS printed pp. 227-242
# The OCR text is retained by its fragment hash below. These replacements
# were checked against rendered AAS PDF pages 259–260 and 264.
VISUALLY_CORRECTED_TEXT = {
    (1312, "p1"): (
        "de77c2fee761fe4ac1533b9dfa5f76086733ecd6db4786ff072c739a9330c917",
        "I o", "1\u00b0"),
}
# OCR-retypeset AAS page 259 renders "maius"; independent historical
# witnesses corroborate the editorial "malus". The original print is unverified.
EDITORIALLY_NORMALIZED_TEXT = {
    (1381, "p1"): (
        "f10b35548a91d2b2cea100422e8de7a0865043127abf2e033b4d6c3e3906a144",
        "usurpât", "usurpat"),
    (1379, "main"): (
        "e7e9f14c8c1c42054149ab3bc21454583a3f5767876eb00511698fb7f69f3f95",
        "sacramen tum", "sacramentum"),
    (1377, "main"): (
        "6ad19f9c19251bfbd5684cb35d42b5a0edd24ace2617a4f3505fa409b749952b",
        "aliénât", "alienat"),
    (1376, "main"): (
        "d7da38334d894d5ad3f576454ba2211e438e4389adfffa74ebfbb9480bedf4cc",
        "profanât", "profanat"),
    (1356, "p1i1"): (
        "6c018c4dc7b6387bdcd56d2c4b4549c6452cb5f25e991687f60fb8bcff191a81",
        "Ordinarius'", "Ordinarius"),

    (1354, "p3"): (
        "d48fb9722d310d7fd51a977280d682177dcf510ca7af8d185ee7b2bf2a472993",
        "reservaverit.,", "reservaverit,"),
    (1342, "p3"): (
        "449fb27abee60d7fe3ca73a59343e244366ca1f3999e662ea6030f4b27aa4faf",
        "alitfer", "aliter"),

    (1327, "main"): (
        "5f7adeb8d6da43d62839139352c2c58ea79b837d3067dc24c64cf940a325bb23",
        "atténuent", "attenuent"),
    (1326, "p1i3"): (
        "f713f8c7103f61eb7eec57e2c6a013863ac6c554d6d0e941bbc6ac35ae2e0256",
        "sit,' eventum", "sit, eventum"),
    (1323, "maini4"): (
        "5581668125a297b123b628915b0849668cb2d73d29fd0e595f1f6c3f083e4841",
        "maius", "malus"),
    (1376, "main"): (
        "d7da38334d894d5ad3f576454ba2211e438e4389adfffa74ebfbb9480bedf4cc",
        "profan\u00e2t", "profanat"),
    (1377, "main"): (
        "6ad19f9c19251bfbd5684cb35d42b5a0edd24ace2617a4f3505fa409b749952b",
        "ali\u00e9n\u00e2t", "alienat"),
}
EDITORIALLY_NORMALIZED_HASHES = {
    (1381, "p1"): "e766ee8643a7327abecb836c8bbedbb1f4fe79340a2459f3757166bf780e3e44",
    (1379, "main"): "86ac31a11792e741d3d2690daf97acb98e3d86c50218c0d5629be070784f0386",
    (1377, "main"): "150468ea412bb44fb38fce52e1743a0ecc812a6e66df4bb5732727474d132b96",
    (1376, "main"): "c1a84157c5df3a621f82dd61d45b5254d5c05d8390ba830ddbba779b9c159438",
    (1356, "p1i1"): "4b04efa38fbe6d64e67ad1d69c3d38c57c21aff799f4215b98804c6bda7ccaee",

    (1354, "p3"): "17743ac7dbb4691fe68e8dcd4f0082a58a03d33256af81ad182a45d743528141",
    (1342, "p3"): "aa4817d6efefef9e9ee75f3a151867a7e0969894cc3e59d4450536bfc53319a8",
    (1327, "main"): "22bd5a4071b1b2be02ead6a31ad4ccbd1dbf989a5b2567d50abbbdb4a86bcf0a",
    (1326, "p1i3"): "8a594d4b8839437bfe5b11cd7fb4a2e9850b5419d2e1bad1fbb63720435029f8",
    (1323, "maini4"): "16b6103f2798edcac106f4d91abdd60d31e71c24f2a6fd8533c50f5d46c9e113",
    (1376, "main"): "c1a84157c5df3a621f82dd61d45b5254d5c05d8390ba830ddbba779b9c159438",
    (1377, "main"): "150468ea412bb44fb38fce52e1743a0ecc812a6e66df4bb5732727474d132b96",
}
# Independent scan of the 1983 Libreria Editrice Vaticana edition. This
# witnesses the corrected readings, not the physical AAS printing. The image
# SHA-256 values identify the exact JPEGs retrieved from public archive pages.
LEV_PRINTED_EDITION = {
    "bibliographic_title": "Codex Iuris Canonici auctoritate Ioannis Pauli PP. II promulgatus",
    "publisher": "Libreria Editrice Vaticana",
    "publication_year": 1983,
    "isbn": ["88-209-1418-2", "88-209-1419-0"],
    "archive_item_url": "https://archive.org/details/CodexIurisCanonici1983",
    "title_page": {
        "leaf_number": 4,
        "image_url": "https://archive.org/download/CodexIurisCanonici1983/page/n4.jpg",
        "image_sha256": "d2588c876a151f1db0fa88b3972196f2d0be8383f28134d07f21b40672374fb3",
    },
    "colophon_page": {
        "leaf_number": 5,
        "image_url": "https://archive.org/download/CodexIurisCanonici1983/page/n5.jpg",
        "image_sha256": "38adfdb672bc78a059e2b3ccfaa35b28b32875db3d580f2c0ee0b302264dbd0c",
    },
    "agent_visual_collation_complete": True,
    "independent_review_pending": True,
    "scope": "Distinct LEV 1983 printed edition; exact original AAS physical print remains unverified.",
}

LEV_CLAUSE_PAGE_IMAGES = {
    239: {
        "printed_page": 239,
        "leaf_number": 270,
        "image_url": "https://archive.org/download/CodexIurisCanonici1983/page/n270.jpg",
        "image_sha256": "e2c99805e08d5128e0504817b76894a63f034235608e51c6030b93c64e40e881",
    },
    236: {
        "printed_page": 236,
        "leaf_number": 267,
        "image_url": "https://archive.org/download/CodexIurisCanonici1983/page/n267.jpg",
        "image_sha256": "2c025baf0ec812b04b2da6bebdcd98515cab7fa4ed896e6e6f36625e07a1e473",
    },

    235: {
        "printed_page": 235,
        "leaf_number": 266,
        "image_url": "https://archive.org/download/CodexIurisCanonici1983/page/n266.jpg",
        "image_sha256": "f3afd48c0d0ee3569c0ca9ae40f8d82cbe2e2191c7be8775d64fc70893956cb6",
    },
    234: {
        "printed_page": 234,
        "leaf_number": 265,
        "image_url": "https://archive.org/download/CodexIurisCanonici1983/page/n265.jpg",
        "image_sha256": "324da25c57693175be62e41fd0a3fa0af9404bba158511475f4360ebdaf678f9",
    },
    229: {
        "printed_page": 229,
        "leaf_number": 260,
        "image_url": "https://archive.org/download/CodexIurisCanonici1983/page/n260.jpg",
        "image_sha256": "58b42698822f5fe2399c24d8bf2ec9a97bc59dc6f425c2216c78e2273f972f11",
    },
    230: {
        "printed_page": 230,
        "leaf_number": 261,
        "image_url": "https://archive.org/download/CodexIurisCanonici1983/page/n261.jpg",
        "image_sha256": "3742f43c640651bb1bde0df5cd9e05a09a681fb85b883f8922229c490ed12109",
    },
}

def printed_edition_corroboration(page: int, crop: list[int], reading: str) -> dict:
    return {
        **LEV_PRINTED_EDITION,
        # The coordinator independently checked the exact c. 1342 p. 3 page
        # image. Other LEV correction witnesses still await that review.
        "independent_review_pending": page != 234,
        "clause_page": {
            **LEV_CLAUSE_PAGE_IMAGES[page],
            "image_dimensions_px": [1500, 2300],
            "clause_crop_xyxy_px": crop,
        },
        "observed_corrected_reading": reading,
    }

EDITORIAL_CORROBORATION = {
    (1381, "p1"): {
        "correction_method": "editorial_diacritic_normalization",
        "raw_observed_reading": "usurpât",
        "normalized_reading": "usurpat",
        "printed_edition_corroboration": printed_edition_corroboration(
            239, [160, 1890, 1360, 1995], "usurpat"),
        "rendered_pdf_page_zero_based": 269,
        "original_print_verified": False,
        "independent_review_pending": True,
        "corroborating_witnesses": [
            "https://www.delegumtextibus.va/content/dam/testilegislativi/TESTI%20NORMATIVI/Testi%20Norm%20CIC/Libro%20VI/LibroVI_Sinossi/LA%20Libro%20VI%20_5%20col.pdf",
        ],
        "qualification": "The pinned AAS OCR-retypeset p. 239 visibly renders usurpât. Separate LEV 1983 printed p. 239 and official Dicastery historical synopsis Latin p. 23 both read usurpat. Normalization is qualified and does not assert physical AAS print verification.",
    },
    (1379, "main"): {
        "correction_method": "editorial_line_wrap_normalization",
        "raw_observed_reading": "sacramen tum",
        "normalized_reading": "sacramentum",
        "printed_edition_corroboration": printed_edition_corroboration(
            239, [160, 1670, 1360, 1783], "sacramentum"),
        "rendered_pdf_page_zero_based": 269,
        "original_print_verified": False,
        "independent_review_pending": True,
        "corroborating_witnesses": [
            "https://www.delegumtextibus.va/content/dam/testilegislativi/TESTI%20NORMATIVI/Testi%20Norm%20CIC/Libro%20VI/LibroVI_Sinossi/LA%20Libro%20VI%20_5%20col.pdf",
        ],
        "qualification": "Pinned AAS OCR-retypeset p. 239 renders sacramen at the end of one line and tum at the start of the next without a visible hyphen. The separate LEV 1983 printed edition p. 239 reads sacramen- / tum, and the official June 2022 historical Latin synopsis p. 25 independently reads sa- / cramentum. The existing normalized clause hash is preserved. Original AAS physical print remains unverified; independent review pending.",
    },
    (1377, "main"): {
        "correction_method": "editorial_diacritic_normalization",
        "raw_observed_reading": "ali\u00e9n\u00e2t",
        "normalized_reading": "alienat",
        "printed_edition_corroboration": {
            **LEV_PRINTED_EDITION,
            "independent_review_pending": False,
            "clause_page": {
                "printed_page": 239, "leaf_number": 270,
                "image_url": "https://archive.org/download/CodexIurisCanonici1983/page/n270.jpg",
                "image_sha256": "e2c99805e08d5128e0504817b76894a63f034235608e51c6030b93c64e40e881",
                "image_dimensions_px": [1500, 2300],
                "clause_crop_xyxy_px": [160, 850, 1360, 960],
            },
            "observed_corrected_reading": "alienat",
        },
        "rendered_pdf_page_zero_based": 271,
        "original_print_verified": False,
        "independent_review_pending": False,
        "corroborating_witnesses": [
            "https://www.delegumtextibus.va/content/dam/testilegislativi/TESTI%20NORMATIVI/Testi%20Norm%20CIC/Libro%20VI/LibroVI_Sinossi/LA%20Libro%20VI%20_5%20col.pdf",
        ],
        "qualification": "The pinned OCR-retypeset AAS text renders ali\u00e9n\u00e2t. The official Dicastery historical Latin synopsis and separate 1983 LEV printed edition p. 239 read alienat. The diacritic normalization has no identified semantic effect. Original AAS physical printing remains unverified.",
    },
    (1376, "main"): {
        "correction_method": "editorial_diacritic_normalization",
        "raw_observed_reading": "profan\u00e2t",
        "normalized_reading": "profanat",
        "printed_edition_corroboration": {
            **LEV_PRINTED_EDITION,
            "independent_review_pending": False,
            "clause_page": {
                **{
                    "printed_page": 239, "leaf_number": 270,
                    "image_url": "https://archive.org/download/CodexIurisCanonici1983/page/n270.jpg",
                    "image_sha256": "e2c99805e08d5128e0504817b76894a63f034235608e51c6030b93c64e40e881",
                    "image_dimensions_px": [1500, 2300],
                    "clause_crop_xyxy_px": [160, 743, 1360, 840],
                },
            },
            "observed_corrected_reading": "profanat",
        },
        "rendered_pdf_page_zero_based": 271,
        "original_print_verified": False,
        "independent_review_pending": False,
        "corroborating_witnesses": [
            "https://www.delegumtextibus.va/content/dam/testilegislativi/TESTI%20NORMATIVI/Testi%20Norm%20CIC/Libro%20VI/LibroVI_Sinossi/LA%20Libro%20VI%20_5%20col.pdf",
        ],
        "qualification": "Pinned AAS OCR-retypeset text renders profan?t. The Dicastery official historical Latin synopsis and distinct 1983 LEV printed edition p. 239 both read profanat. Normalization removes only the anomalous circumflex; no semantic effect is identified. The original physical AAS printing remains unverified.",
    },
    (1356, "p1i1"): {
        "correction_method": "editorial_punctuation_normalization",
        "raw_observed_reading": "Ordinarius'",
        "normalized_reading": "Ordinarius",
        "printed_edition_corroboration": printed_edition_corroboration(
            236, [220, 860, 1210, 925], "Ordinarius"),
        "rendered_pdf_page_zero_based": 266,
        "original_print_verified": False,
        "independent_review_pending": True,
        "corroborating_witnesses": [
            "https://www.canonlaw.info/1983vatorig.htm",
            "https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html",
        ],
        "qualification": "The pinned OCR-retypeset AAS PDF visibly reads Ordinarius'. Distinct 1983 Libreria Editrice Vaticana printed edition p. 236 visibly reads Ordinarius without apostrophe. Removing the anomalous apostrophe has no identified semantic effect; original AAS physical printing remains unverified and separate review pending.",
    },

    (1354, "p3"): {
        "correction_method": "editorial_punctuation_normalization",
        "raw_observed_reading": "reservaverit.,",
        "normalized_reading": "reservaverit,",
        "printed_edition_corroboration": printed_edition_corroboration(235, [140, 1990, 1380, 2110], "reservaverit,"),
        "rendered_pdf_page_zero_based": 265,
        "original_print_verified": False,
        "independent_review_pending": True,
        "corroborating_witnesses": [
            "https://www.canonlaw.info/1983vatorig.htm",
            "https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html",
        ],
        "qualification": "The pinned OCR-retypeset AAS PDF visibly reads reservaverit., matching extraction. Distinct 1983 Libreria Editrice Vaticana printed edition p. 235 visibly reads reservaverit,. Removing the anomalous period has no identified semantic effect; original AAS physical printing remains unverified and separate review pending.",
    },
    (1342, "p3"): {
        "correction_method": "corroborated_editorial_normalization",
        "raw_observed_reading": "alitfer",
        "normalized_reading": "aliter",
        "printed_edition_corroboration": printed_edition_corroboration(234, [140, 495, 1380, 720], "aliter"),
        "rendered_pdf_page_zero_based": 264,
        "original_print_verified": False,
        "independent_review_pending": False,
        "corroborating_witnesses": [
            "https://www.canonlaw.info/1983vatorig.htm",
            "https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html",
        ],
        "qualification": "The pinned OCR-retypeset AAS PDF visibly reads alitfer, agreeing with extraction. Distinct 1983 Libreria Editrice Vaticana printed edition p. 234 visibly reads aliter, independently collated by the coordinator from the exact image hash and crop recorded here. The revised authoritative Latin text also reads aliter. The normalized reading is independently corroborated; the original AAS physical print remains unverified, and the source distinction is preserved.",
    },
    (1327, "main"): {
        "correction_method": "editorial_diacritic_normalization",
        "raw_observed_reading": "atténuent",
        "normalized_reading": "attenuent",
        "printed_edition_corroboration": printed_edition_corroboration(230, [140, 1100, 1380, 1330], "attenuent"),
        "rendered_pdf_page_zero_based": 260,
        "original_print_verified": False,
        "independent_review_pending": True,
        "corroborating_witnesses": [
            "https://www.canonlaw.info/1983vatorig.htm",
            "https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html",
        ],
        "qualification": "The rendered OCR-retypeset PDF includes an acute accent in atténuent, matching extraction. Distinct 1983 Libreria Editrice Vaticana printed edition p. 230 visibly reads attenuent. The accent removal has no identified semantic effect; exact physical AAS print remains unverified.",
    },
    (1326, "p1i3"): {
        "correction_method": "editorial_punctuation_normalization",
        "raw_observed_reading": "sit,' eventum",
        "normalized_reading": "sit, eventum",
        "printed_edition_corroboration": printed_edition_corroboration(230, [140, 838, 1380, 980], "sit, eventum"),
        "rendered_pdf_page_zero_based": 260,
        "original_print_verified": False,
        "independent_review_pending": True,
        "corroborating_witnesses": [
            "https://www.canonlaw.info/1983vatorig.htm",
            "https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html",
        ],
        "qualification": "The rendered OCR-retypeset PDF includes an apostrophe-like mark after the comma in sit, matching extraction. Distinct 1983 Libreria Editrice Vaticana printed edition p. 230 visibly reads sit, eventum. The mark removal has no identified semantic effect; exact physical AAS print remains unverified.",
    },
    (1323, "maini4"): {
        "correction_method": "corroborated_editorial_normalization",
        "raw_observed_reading": "maius",
        "normalized_reading": "malus",
        "printed_edition_corroboration": printed_edition_corroboration(229, [140, 605, 1375, 724], "malus"),
        "rendered_pdf_page_zero_based": 259,
        "original_print_verified": False,
        "independent_review_pending": True,
        "corroborating_witnesses": [
            "https://www.clerus.org/clerus/dati/2000-02/12-2/DirittoCanonico.rtf.html",
            "https://www.jgray.org/codes/1983CICLat_annotated_tablet.pdf",
            "https://www.canonlaw.info/1983vatorig.htm",
            "https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberVI_la.html",
        ],
        "qualification": "The pinned OCR-retypeset PDF renders maius, matching extraction. The editorial malus is corroborated by pre-2021 transcriptions and the revised Vatican Latin. Neither the 1983 OCR appendix nor the 1988 AAS corrigenda lists the discrepancy. A distinct 1983 Libreria Editrice Vaticana printed edition p. 229 visibly reads malus; exact physical AAS print remains unverified.",
    },
}
AGENT_VISUALLY_COLLATED = {
    # Rendered AAS PDF page 257 (printed p. 227), compared clause by clause.
    (1311, "main"): "f1a1e2573488a25de91d21d1c8a04bb2a532ca7d8e5e20d05b1f1b1574d20dfd",
    (1312, "p1"): "5854129d05d98d7208f89f3533b07700a1b8352f94202d3cab196367ca62aa6b",
    (1312, "p1i1"): "d273fb1b0ad179157bbd122d8549b65ea12f6a733ea7a9e6c36fceceb7881d1f",
    (1312, "p1i2"): "4dcff089865c80f53cf3a26210fbbf91dde97cdfcbe015328ca692045d005f75",
    (1312, "p2"): "8214d892901863c57fcdc810fdf5a6fab23b0507d2ae75e8d3be7a90fbdb2e70",
    (1312, "p3"): "a042ac9395a5146f4793469f34ce9691fb8e6c846f9e3a96746f9561d7fc0c99",
    (1313, "p1"): "ea3d82fc5c20cd090955fcacc60104cdf271c836b918ab084bafc7c6b6295475",
    (1313, "p2"): "3380b8266c835c67c6e44b0caf5f72ff512c102e5a02de3b506e5357a95d6939",
    (1314, "main"): "7d44ac69ae2204a5d0ef2c17f65af394c2ddeaf2280ebb4c030f50472fb2e0ab",
    # Rendered AAS PDF page 258 (printed p. 228); §2 is entirely on this page.
    # The superscript editorial marker after "ecclesiasticam" in §1 is
    # retained in the source transcription, without assigning it legal effect.
    (1315, "p1"): "b0b8f58cdfbbc1e7bf82c6589af3397a4cde3047b2183c7a56a37c501f59cd33",
    (1315, "p2"): "f0726154278ff6f75f1e95ea6794ad291ed71010c4f55e0cbe14af190448d0e8",
    (1315, "p3"): "91a74eca6c1ce66eb65aec9c9aa9700ebe3fcb27deb1ac5958d1d0ed62d55efc",
    (1316, "main"): "30844056ccea3ae4fa12817229dbec3fce1ed5e2d8fff34616db5415000e82a9",
    (1317, "main"): "e6a9ae11771d4be4fd871f6685ae98a824b310b736ccdc79bec4ba977b7f22ea",
    (1318, "main"): "d353d6a550061e75239ebaaaa825f4558da18fb59aa12c17038aae89875f9a2c",
    (1319, "p1"): "6913e8e38c5f449722c75a66d9f83bf384cf79c4cb114c1906c726d967102fed",
    (1319, "p2"): "7e35158394c33bd9cd9e0cfdb36adabf1df601c800cbd242fab32cbd966aea49",
    (1321, "p1"): "93ca3bc0a79d9c3d878f250ba8474d1038551890719e36d865e1e5a5038419f1",
    (1321, "p2"): "c3f868e819090f296d7cb26ea0b1a6c8ca915255ee38cd5f517d34ce731d9080",
    (1321, "p3"): "c737f6d3f7bbc9d0ecf35f7824c12455a3ec2e1c6bbc86594964ea7db50b0d19",
    # Rendered OCR AAS PDF page 259 (printed p. 229); item 4 is separately
    # editorially normalized because the rendered PDF reads "maius".
    (1323, "main"): "67fd19eb846a33069a30e6a64b274187330d30d9a0fe6d1f2ecc9495b7766750",
    (1323, "maini1"): "aaf68e79894086ba674a7a75d138a746f1291fa61b96fd4cef3ca85546d5b24c",
    (1323, "maini2"): "4909a9ae4e684beef6e4171539013de1d8a07d4b3fe1fd8e68754389f664f771",
    (1323, "maini3"): "cf65e08a0420bd4d70420d1b8411671d71822476c512dacdfae4d45e857aa29d",
    (1323, "maini5"): "5c2614a588fc45e1240a4639f424bdc94d52a28b1d9334289e668a4f050e321b",
    (1323, "maini6"): "50aa40b07c277cee3b114bd5e79a3573b8d1127df0d18646e84404c49a4bf69a",
    (1323, "maini7"): "299d75873325ea80759d42393aa930d06f4b9230ab6c83b7a0d4cfa39978e29b",
    # Original c.1324 spans rendered pages 259–260.
    (1324, "p1"): "f31e4d31f8577355745ffb44bc6c83a11d4ff79fb7c9105c2c36e7670f2cc6b3",
    (1324, "p1i1"): "6b6e6395e1a49fcf6a3eb3fb7b8b1ff683a6996581791cd94842e955e2a9f26c",
    (1324, "p1i2"): "a985abba79e18af3e5833c84ad66ff8491addfae44328f0389f42d928a89bf87",
    (1324, "p1i3"): "6dfb0b9c185a32a57c9dd7da914d6e8b8af42b6cc1d1ef01c1e5b117079aee0f",
    (1324, "p1i4"): "7d4b08a1004ec79517b5f87ea97e0cf60007cfeeebfdcb07024bb484a8ab8ca9",
    (1324, "p1i5"): "e0d75ff2cadf4d52904c3893c2b9a7975ff84937750b01ec1dd84233f5a98322",
    (1324, "p1i6"): "0ceaf05714b3237e8ca634d237eb4ad40d177b0b9c59d92790e3f6c8e21672d6",
    (1324, "p1i7"): "d358cfd7f69eb15c4ee4707b5301a0b905d77264085736a786f0279f69cef123",
    (1324, "p1i8"): "63c2763ab3d052567c6e5f0ef6f337babd900a9d3dc298b2a8104903cfacc190",
    (1324, "p1i9"): "6236eb5f504f6f7593891d2333147ebc3a44d9f6b7f4a1a2c9f7cce16ce6113e",
    (1324, "p1i10"): "ec3c7822f704d787b671a8e4ba0ef2d356a32f2277f172b5a7bcd594da565667",
    (1324, "p2"): "dc007cc725b98e612e59661193529fed9b854f2e93de26c64757b8556082dd86",
    (1324, "p3"): "44047e76f611fca7affd3ceb0f0f77c1c81c0cded10ee85067fa2b24405eb2d3",
    # Rendered AAS PDF pages 260–261 (printed pp. 230–231).
    (1325, "main"): "e6fcb9d222b12a2dd3ecb638bf528aa8240d535bba54a883a50c9c163c2c9d5c",
    (1326, "p1"): "4bfa1ccdefcacbc0687a74f14cb3609bc3aebb74399637e76c9e13697f2da100",
    (1326, "p1i1"): "c66c97d7471c6bdd2c554c99298a8f0c57587beb70044edf58821a9df86be2d0",
    (1326, "p1i2"): "7ef6fee280357ba1e7ef063de3b69dbd23a265fe315a5eb64249b84c9628c9d9",
    (1326, "p2"): "b877f35ecf96d1601300b7233e8b1675b3c8a9d8be64589d00bf008634d0a606",
    (1329, "p1"): "d00df1cafc3f06f47574fd8bd8fc2605b95d6140abec39d4542f2c2c009ed9a2",
    (1329, "p2"): "6464ab7e85ce337439845cadca492340ae6a4aba4bd97edf9e80a4358557123f",
    # Original censures, rendered AAS PDF pages 261–262 (printed pp. 231–232).
    (1331, "p1"): "50a405d6671bddb22789a59d75a5acf47a83296832043dcbae92f0fee6698c4b",
    (1331, "p1i1"): "4efc019a162c548d6fcfa8de2de6502935282a4c78fb09faa912ef84f0dd1d38",
    (1331, "p1i2"): "5c9211912c8a46b6cb629005f3d37a3954f536fc2c7d82b6f22ee16febf85226",
    (1331, "p1i3"): "871d85b6edde4b3057d1344b15c2c5f4e2a26692e930df5f0f3113255f154507",
    (1331, "p2"): "f0770948119f26b75328be9bf7ae4257afa9d317c3080696866831092ce8036d",
    (1331, "p2i1"): "2b7e948045eadb2980f647009deb6f94252664377b5fbd382e24497522c16ff2",
    (1331, "p2i2"): "4ecfcedde02ae775f1793c0dbaad35d40200d74fc700f42de62c49811764eca4",
    (1331, "p2i3"): "6c4a5ab2f4226ef5e6768fe09eb831b0ca20e8be71c3725db3ef94fb72038f6d",
    (1331, "p2i4"): "870b16cdec34686bd48e1047047529458571c2fa85a3aa237a29e59ff92c6afe",
    (1331, "p2i5"): "adf78afed7afda2e8ff00129ecc5d52ae5f32a05f3465f7543523003031219cb",
    (1332, "main"): "18ccb205ba84bca2b901bd9702f6a4e97811cb1775765e5818b0434d72dca995",
    (1333, "p1"): "d348b4cc34b274b52d9619d5d20a800498f76dcde1bdf6d9b7c9cd2189d3ecb1",
    (1333, "p1i1"): "42438c4a3e8c6056730a5715d4da9647d71af8e7b3bfd6a52fe256717840f4cf",
    (1333, "p1i2"): "a16e9b2679dc468826afee2d06dafeb6349b8ffa9edb0e382f5771a325cd343b",
    (1333, "p1i3"): "670a8c458906a5064d91fdc12415fcd852ac4ad3fa82d1658b3edb4c0872f81b",
    (1333, "p2"): "62501e60c279d36b0251c0bb4b1dbb15ccc2bb2069f0dbe7936a78141dfda955",
    (1333, "p3"): "38a79bfbb7d94796ade9df1e11df7ad1f6d982d5e65acd4ed9a30e08da775ebf",
    (1333, "p3i1"): "0f52145a8fd4f1930175b645b77f4e58b30b1e8011e8dd2d431aab8471c1ee3e",
    (1333, "p3i2"): "9f33a124480bf8fae546e1dfcc7c1dabee966144ca3263fa565c2f5df32cd93c",
    (1333, "p3i3"): "5824315cd30b1750d1885d646298c34bfe98eb80bb9865a5a1cce4c4730dafac",
    (1333, "p4"): "581f360fca7e78444e73d874a7555fe676accc42223c8ba980efeeeb74c2e53c",
    (1334, "p1"): "4edd7e1c172d539c1b8f84707e32689ec3aaee51c236de7ccdd22de8067d7391",
    (1334, "p2"): "60847bae7851646219e32384a1908c6de810c5991c38abe4301360991f15e86a",
    (1335, "main"): "d10cd7747e46aff63db8f9a42ae50cc8b443f59c9912b82c6e2ca06199c3290f",
    # Original expiatory penalties and application, rendered AAS pages 262–264.
    # C.1342 §3 corrects pinned OCR "alitfer" to the printed "aliter".
    (1336, "p1"): "1350340d5a7dc08e60c9dde459d32b54e0f3ee5ff5f7377a076101251af2811b",
    (1336, "p1i1"): "7c0178b76cf7bbaec0df6e29e59667c38448dfc2697bb3a7b55cd08829bbdb2d",
    (1336, "p1i2"): "1d7813a34d2bb93e6a91957690f03461785d98c61ec549fe6a85f759a6542764",
    (1336, "p1i3"): "4ca825d9a7a3b32e7845a25fa5ea43215ff3cf400e847b007baf16f94146e5e8",
    (1336, "p1i4"): "de899881410998767cb51bb69f94ee155bfbf786000855c8bb32f9c50d5fdb8d",
    (1336, "p1i5"): "93fedfb7b2b7dc9de97f60eeff31be641132919d3d0aeb7f2b8d47f8244c1423",
    (1336, "p2"): "150b7dca2abfb430a59c5f02ca6bbbe25e5409e7b201679194518315189c5323",
    (1337, "p1"): "c06069238777c6a2b603e5c873a67882855b4895e171cf29929d4fb549a15854",
    (1337, "p2"): "b5ed90a41feed4149ab831abb0852e0f0204561cce671e14248d10313df6cb3f",
    (1338, "p1"): "f0c223020c9877fb06eb1c0fcdaae3ecab8bb135ba7d23c8b33d73f93f3d3905",
    (1338, "p2"): "87ddb31baf64f206fa42213d9eb7eadf2f383e34733bc0a783a4caedf8261361",
    (1338, "p3"): "21943bb0e31507840dee0853e4af6e68b688d0eba5ccf1cd8ea5b999e4105aac",
    (1339, "p1"): "0f4f9dd346066a84941a2cc315f3997f678e7f91e639aa0b381d253737e4629e",
    (1339, "p2"): "5f20f68db39363c4cfba2860ba82f0b4f1fa9628a37fae56a0ce69473b24d72b",
    (1339, "p3"): "4db1be4eb475e328f0752294f37c5ecce39e3a76a0cac1455cfb3f2aaba81f18",
    (1340, "p3"): "b128ffea12bbeed62df5e4ab2e0914110d2256b4cc0090077f13d07a0bcd0cbf",
    (1341, "main"): "38332b5d4ae8a14ae5d4bb19171ebe5d4e832e408bf51351946279ebd9eca912",
    (1342, "p1"): "8d371734695ccda91b623988761579278d022715ea3f5316144dc10c2fdfe684",
    (1342, "p2"): "b42ed4fefd7987786d3f5e836d7c814c716c31911b9d13c82af6f6370d41171e",
    (1343, "main"): "eda3796ca122c2fdb15316c7849fad0619ca202265edda47969f945c998aaed1",
    (1344, "main"): "f82bec927a465706644a4e368d2ce0a797f0b4c181d4def4609321ea5b8de0d2",
    (1344, "maini1"): "48a3720ef47bb8ac2ef303fe6d4812c28f62fcab7589eeb8206dfbedc996b34d",
    (1344, "maini2"): "21e1e2b8326fb809d97264128dcea460ba3eab429c6b473194e5058844ce6186",
    (1344, "maini3"): "95c9e4561bb84fe5dbf65cb645582079d456334e4886cf24eea2b45ceae646bd",
    # Original penalty application and remission, rendered AAS pages 264–266.
    # The anomalous punctuation in c.1354 §3 and c.1356 §1 n.1 is editorially normalized against LEV.
    (1345, "main"): "9d25162b76ea4cdd5c40c6e3a8c5bfc0781918ee4fc8b1ee625751d936e1cef8",
    (1346, "main"): "5cec0a512512aa3e06978bd23dce8a89c27942e144cfffa59a75c37eafa287de",
    (1347, "p1"): "6339e20397c5467e94b06b1ad12f2fe7a0598cbbe16703d9a56536f60e32e9ef",
    (1347, "p2"): "d43dc2902bab4791a4a81a16b7faeaf7ca18de7aae7af03580b01aa09ddcc118",
    (1348, "main"): "05387ec3f877556afb48ecd2027e6a7a000de6b705e236008351167dbd5cbc8a",
    (1349, "main"): "b0d364abc9ba6842769806f622fcef93458192945fd87adac33463503073ee1e",
    (1350, "p1"): "6642a55ed6735c07ea0231135f8d547cfaaf782d5e411fad2c1fef80a003c788",
    (1350, "p2"): "d1fdb6289f3792ef317628edf429b387474feabadad44557f368af812fed2d0f",
    (1351, "main"): "a86d2a95021088996d73ff12a993d3cf0cdd393f44df2d5290df3cfaa4dfb100",
    (1352, "p1"): "0a3b0446a50f241be4721e275bd32f45ec945d0f295a36890913a0e37b01b0ad",
    (1352, "p2"): "89a264982ab2127816a6c0d7fd12afd50a07453ff9ad53d9b2d581b771611560",
    (1353, "main"): "38c3456ee42c49ad4fdce7a3e51feb34de14deb4375dd19f0477dc9e2daca547",
    (1354, "p1"): "0adc5e92b4a783f13a0f22a590e042752080305c25d1c16f8f20ff4f85edd517",
    (1354, "p2"): "3af6bd8956c954d8c8444bdcb192603cb160cc09d55aadf751bb134d036bcb4e",
    (1355, "p1"): "4623e0f4797a8bf8be7bb47eae39cc1faefe328c2289a44f945b18c4ad136cfe",
    (1355, "p1i1"): "629137f40ddb4d99fff01b7246d6c1927db626ace3d03e50ab45d14766652c69",
    (1355, "p1i2"): "4ece8376cea493a1c998935f50cce06ed75a8e49fb6c717e172648a7d9e3bd14",
    (1355, "p2"): "b173ab0d542e3d0c014d6a0a064ae2e6f7d79566fdffcd3e25cb888f7cbb1bce",
    (1356, "p1"): "b376a4d847d7dd45636c73655ab18f80ad72782af685cab4843f4a5f72361a51",
    (1356, "p1i2"): "29f758a0f1894e23218d69ea23f1f661fc9920dd296d9f004f7021582b1adf19",
    (1356, "p2"): "0c4f4c95b531facdc6e38e8a95ebbf32e246d51944a3174c6c391d0f054c5479",
    # Original remission, prescription, and first named offenses, AAS pages 266–268.
    (1357, "p1"): "69a8e465a079b3de7f03714280283203bd83c223f4005b8646e99805e01acd7f",
    (1357, "p2"): "dd9214df1d545f6e57be5fde70ea18952fef7f84268bb64ec8bdaed68b7669e3",
    (1357, "p3"): "94d46244fb9dcf79a285876804bc8c0ec03aad16e6e2e73d0cd5979b442483d0",
    (1358, "p1"): "73212b30cd81b6ff280412cfabb176f3e3dbc984d7acdc47302da819d52c8e20",
    (1358, "p2"): "3c88222a2b20544e2dfa562f9221f4158b55eb2d3992d78b3c60a6df3a087eed",
    (1359, "main"): "be6dc9443a975cfbaff094092382ee96cc8a9747cc573fcd2b217120e2182a93",
    (1360, "main"): "25005126de247303cc1304a8b4ef2fcefee5bd910de875c1def61bbaca63affe",
    (1361, "p1"): "e0d61391188c75c154153d4d4a6157daea1734e778e362064d38ee5d96884ba7",
    (1361, "p2"): "1ef1dbaebe043fa38b680a14be9c53eab321116117cacbeaa52da20dbc130a64",
    (1361, "p3"): "fb86e58551c70e8776dd5e9551739ad95f5bba14c7b01a53cc51f6e149927a7f",
    (1362, "p1"): "80377064a15cd6170e210ae65d00a63f9af27320bbbc5e12d232b814d3390de0",
    (1362, "p1i1"): "62a64e0e073c45350acee6ee604b0bde1a32028ceff52337f19cb5212096049e",
    (1362, "p1i2"): "bcb9364c312386acd366bf1f92e0bc8fe32f8a105f597b79f391470d79005b9c",
    (1362, "p1i3"): "5bd8a542288805f4a4f0a1e0743ddada432fcb27f87a1eefef233af2ba005cca",
    (1362, "p2"): "bc620a0cd013c2771884078affd492980c9c3bb629cb66cffe1b4f364d81657f",
    (1363, "p1"): "8c64b3d9db0676dfa2d6fac1ce1b93dfccdedef08c469d1e708d7dd87a7c3f34",
    (1363, "p2"): "a75774c1c1061ae50febc811060def47e93375bd0d31e1c4b6c4cfd1717ff892",
    (1364, "p1"): "9f30be607de96111a203db9c2ecadf63a220f77d1f9655e13be29b7d34f8b629",
    (1364, "p2"): "ce91cc4d941c8d6ba3f415b6cd967f4d548fc0ffaceb004f97b1e4e3e1678023",
    (1365, "main"): "e62d69e839d30902207d544f2cd7894127d3816496b4c664a4a317f4558d1daa",
    (1366, "main"): "4ca2ea1f809b13f954930fd20c89a32679c1823564b9911d8508d1997385b352",
    # Original offense provisions, rendered AAS pages 268–270.
    (1367, "main"): "c3c94e46cb4425bc5de421c68f5ff7442e827a3228e0763f3e1e0a585afba297",
    (1368, "main"): "af85f98b8237188ce694c4913e9106ceb74457de4756d2854b7b4cf450d37940",
    (1369, "main"): "4d1ce4387c05a37ffc09cf89280a5779ad31e1804511a89312e0ba7ce6b8f6a7",
    (1370, "p1"): "82dd687bf5b686976c7e564aa37f71cab837858d0926be51e443528d999ff61e",
    (1370, "p2"): "e3a79efd30079048851feee035da4d978577c0cbbfd989785e36a7c3632e49fa",
    (1370, "p3"): "5910bc1f6d4ca08e6ecdd4544578ece3c3960d00155f5678815f29558efb0a00",
    (1371, "main"): "8e7ad63fa9d87f5032c7d158009a4551181d995b637474be661c40d37559bf98",
    (1371, "maini1"): "b4fc21991d94302ce220929142a6d94c2ef936ee761c462157607b870448786c",
    (1371, "maini2"): "6a1dc05f14f2c58f89b4e3d64bb24adc92c99deb4e0ab1a5ec812b754ab5d517",
    (1372, "main"): "5720b709870fcfb8c174b1d95e001df02454bfce94d86fcf6533ec80a2858ddc",
    (1373, "main"): "fd46a8b03ca1c1666af04b0a7630aa24ffea47b43e627d2b955dd59103a02127",
    (1374, "main"): "fd45dd7e9a335f00549ffd8b918455bb59de489f23eaee6a033642a6a4f39785",
    (1375, "main"): "1db9ba60e54c65359b80dccdb8152bfe4b126b28889732db8f74e8959d42ba96",
    (1376, "main"): "c1a84157c5df3a621f82dd61d45b5254d5c05d8390ba830ddbba779b9c159438",
    (1377, "main"): "150468ea412bb44fb38fce52e1743a0ecc812a6e66df4bb5732727474d132b96",
    (1378, "p1"): "b266100b101b8d0c97a1af20c4ebb4d893642cd34b821c608173bfb90bcbf9f9",
    (1378, "p2"): "986c01cf84f085b8d2327194773642295e7931b9c31347483cacb5253569f99d",
    (1378, "p2i1"): "12117b2736cf9eb722f90069a252e36ba01b1ead22d2dc06fc9b23e11837c331",
    (1378, "p2i2"): "5347f08ec0a4814088feebfca5dc2d7fff62bc259a81ce40a227a4eac0015c8d",
    (1378, "p3"): "a4e24da8375eebf03011c358e8ae28f16f6f84588339828029c3607971955552",
    (1380, "main"): "83ba31b9652d34171f93df001c0bdfc65df8478e1ec0673ee4415ba30e8285e6",
    (1381, "p2"): "c36031a8cb74b90115740009c6502503900a4fea7b33e1eb649f9ec7e6df538c",
    (1382, "main"): "a61de3852ddf7c8022c7932d5702f8083b7288e7a06b0b0178e39965f655a367",
    (1383, "main"): "194799eab8ebcbe652ffed384eb199649346cd559691418fb08182d4310c9f92",
    (1384, "main"): "dc305608e6d8846f1dd5234d656c8b8aa58d703e2b02ee4ae58caf68d9a984eb",
    (1385, "main"): "d81593c3ca117e45ae4270bd37a95a0166fa6ead1966771ad25d84502453110b",
    # Original offenses in AAS pp. 240-242, compared against the rendered pages.
    (1386, "main"): "de18e62fef64a0f623d46f337284df6aa658696f2dc68f63282bf0cdd2a6ef43",
    (1387, "main"): "636b4e689481205d7bbadf4b08461f23c008317e09330225d42eff4c741f8064",
    (1388, "p1"): "0d928166cb2f52acfc77071c109d274daa57d7bcf98fe37cb5dffc4e5e9b1af9",
    (1388, "p2"): "de76bbd7a5c0301bcb6a035af02104e805f7f3ba03fa0e13322f0e7063b474e3",
    (1389, "p1"): "4aa1c080f7a3c91ea046a24183264f83d2bc06115e6f02c8c53473ead677f9d7",
    (1389, "p2"): "b9c444fdce9acab7ff1ec067e7fb8793a53e6ed1d0097d88615e05339025a738",
    (1390, "p1"): "92bed637667a17005b348e24777c49447eae5119a09b870e18b342651e80804e",
    (1390, "p2"): "ce2d271dd9dc75234ea18d0ec2db2e3af3f6213f521f952b0c2dc680c1d408c2",
    (1390, "p3"): "e8ec30f4ff6ecbcaf4f22f0563d404547bd8b598cd1d68b16f9ef7698036442c",
    (1391, "main"): "362b078af9cc0400402bf23dd21eb416c04371ce5dad68deff8ed710f465fdd1",
    (1391, "maini1"): "9c57ad2f65c6052459ba731c15d9abe343cb245342a5f7217ad405964ef6ec81",
    (1391, "maini2"): "73975987ecc088aefc13ab9fa8f48c1194e7790161d65e7d516e97d6722db60b",
    (1391, "maini3"): "ba15a2263d07349a802971c60d2115f9ffaedce3e71791417ed13d01ea30f801",
    (1392, "main"): "907d9db05fd2adfa8d0eb1422a5dd301936a591889bfbd38a23c894d778a054f",
    (1393, "main"): "217699c2a77c91956c5a038dd7174b6ba5d5ddbde278f3e480bd13c57c4de540",
    (1394, "p1"): "9a7d3fb6901aaae7bdf7d1dc63b8fc90180e65aad10568282eec484e9b31eac0",
    (1394, "p2"): "afa7ed67bb94265b09b49189f91e4b1e7506bec0eb893574c6b69a26fc88705a",
    (1395, "p1"): "9d6eb0aadf7ab96dab2a57c88b48c0e7f12193b6e8814c65e551513262dd93d5",
    (1395, "p2"): "c203aecad19ed142e850630b02f20d6352771cdf17793b183493d1c66f06c4cb",
    (1396, "main"): "1e9a655cdf23e376d947c103d6529c01953b6522583645e904e007f790b35a60",
    (1397, "main"): "ac7b391efc1bba47d10b5b5ebf80258d826e3e39ee70f52a6bc8b9520d3fff65",
    (1398, "main"): "6a2daa6ac7ecb26268bbe132d09e1b067129c2ed373393f4614bd91c8867afe4",
    (1399, "main"): "e4fed5a89ad4221e82b80e9a9e978d125fce6b4dff976a5a70c0808a5fa43f60",
    # Rendered AAS PDF page 260 (printed p. 230), compared clause by clause.
    # This is transcription review, not independent canonical or legal review.
    (1328, "p1"): "92e21b4c278a20209aee0876cc8a01343015164b40a8a95ab728b12fbf27a776",
    (1328, "p2"): "8d1fd997dc62486777dea055977eb664c36068f9f3dc8b29addf05b813d5a0ee",
}
AGENT_VISUAL_COLLATION_DATES = {(1312, "p1"): "2026-12-20", (1348, "main"): "2026-12-20", (1353, "main"): "2026-12-20"}
HEADER = re.compile(r"(?m)^Can\.\s*(\d{4})\s*(?:[-T])?")
PARAGRAPH = re.compile(r"(?m)^[ \t]*§\s*(\d+)\s*[.]")
ITEM = re.compile(r"(?m)^[ \t]*(?:I\s*o|([1-9]\d*)°)\s+")


def digest(data: bytes | str) -> str:
    if isinstance(data, str):
        data = data.encode("utf-8")
    return hashlib.sha256(data).hexdigest()


def normalize_fragment(raw: str) -> str:
    lines = []
    for line in raw.splitlines():
        stripped = line.strip()
        if re.fullmatch(r"\d{1,3}", stripped):
            continue
        if stripped.startswith("L I B . VI") or re.match(r"^PARS\s+[IVX ]+\s*-", stripped):
            continue
        if stripped and len(stripped) > 3 and stripped.upper() == stripped and not any(c.isdigit() for c in stripped):
            continue
        lines.append(line)
    text = "\n".join(lines)
    text = re.sub(r"-\s*\n\s*(?=[a-z])", "", text)
    return re.sub(r"\s+", " ", text).strip()


def sections(raw: str, markers: list[tuple[int, int, str]], default: str):
    if not markers:
        return [(default, raw, 0, len(raw))]
    result = []
    if raw[:markers[0][0]].strip():
        result.append((default, raw[:markers[0][0]], 0, markers[0][0]))
    for i, (start, end, identifier) in enumerate(markers):
        stop = markers[i + 1][0] if i + 1 < len(markers) else len(raw)
        result.append((identifier, raw[end:stop], end, stop))
    return result


def split_canon(raw: str):
    ps = [(m.start(), m.end(), f"p{m[1]}") for m in PARAGRAPH.finditer(raw)]
    result = []
    for parent, content, parent_start, _ in sections(raw, ps, "main"):
        if not normalize_fragment(content):
            continue
        items = [(m.start(), m.end(), f"{parent}i{m[1] or '1'}") for m in ITEM.finditer(content)]
        # A numbered run must start at 1 and proceed without duplicates/gaps.
        if items and [int(x[2].split("i")[-1]) for x in items] != list(range(1, len(items) + 1)):
            items = []
        for identifier, piece, start, stop in sections(content, items, parent):
            value = normalize_fragment(piece)
            if value:
                result.append((identifier, value, parent_start + start, parent_start + stop))
    return result


def build() -> dict:
    source_bytes = SOURCE.read_bytes()
    if digest(source_bytes) != SOURCE_SHA256:
        raise ValueError("1983 AAS Book VI source bytes changed")
    pdf = pymupdf.open(SOURCE)
    pages = [pdf[i].get_text() for i in PAGE_RANGE]
    starts = []
    text = ""
    for page in pages:
        starts.append(len(text))
        text += page + "\n"
    headers = [m for m in HEADER.finditer(text) if 1311 <= int(m[1]) <= 1399]
    numbers = [int(m[1]) for m in headers]
    if numbers != list(range(1311, 1400)):
        raise ValueError(f"1983 AAS canon headers incomplete: {numbers}")
    rows = []
    for i, marker in enumerate(headers):
        canon = int(marker[1])
        end = headers[i + 1].start() if i + 1 < len(headers) else len(text)
        raw_canon = text[marker.end():end]
        first_page = PAGE_RANGE.start + bisect.bisect_right(starts, marker.start()) - 1
        last_page = PAGE_RANGE.start + bisect.bisect_right(starts, end - 1) - 1
        clauses = split_canon(raw_canon)
        if canon == 1312:
            # The source's §1 is a lead-in followed by two numbered items.
            # Keep the parent witness over the complete visible §1 span while
            # retaining the narrower child rows for item-level mapping.
            p1_start = next(start for identifier, _, start, _ in clauses
                            if identifier == "p1")
            p1i2_end = next(stop for identifier, _, _, stop in clauses
                            if identifier == "p1i2")
            full_p1 = normalize_fragment(raw_canon[p1_start:p1i2_end])
            clauses = [(identifier, full_p1, p1_start, p1i2_end)
                       if identifier == "p1" else clause
                       for clause in clauses
                       for identifier in [clause[0]]]
        if not clauses:
            raise ValueError(f"No historical clauses parsed for canon {canon}")
        for identifier, value, start, stop in clauses:
            correction = VISUALLY_CORRECTED_TEXT.get((canon, identifier))
            if correction is not None:
                expected_ocr_hash, old, new = correction
                if digest(value) != expected_ocr_hash or value.count(old) != 1:
                    raise ValueError(f"1983 visual correction anchor changed: {canon}:{identifier}")
                value = value.replace(old, new)
            editorial = EDITORIALLY_NORMALIZED_TEXT.get((canon, identifier))
            if editorial is not None:
                expected_ocr_hash, old, new = editorial
                if digest(value) != expected_ocr_hash or value.count(old) != 1:
                    raise ValueError(f"1983 editorial correction anchor changed: {canon}:{identifier}")
                value = value.replace(old, new)
                if digest(value) != EDITORIALLY_NORMALIZED_HASHES[(canon, identifier)]:
                    raise ValueError(f"1983 editorial normalized clause changed: {canon}:{identifier}")
            collated_hash = AGENT_VISUALLY_COLLATED.get((canon, identifier))
            if collated_hash is not None and digest(value) != collated_hash:
                raise ValueError(f"Visually collated 1983 clause changed: {canon}:{identifier}")
            raw_piece = raw_canon[start:stop]
            absolute_start = marker.end() + start
            absolute_end = marker.end() + stop
            rows.append({
                "stable_id": f"CIC:{canon}:{identifier}@1983-aas-{SOURCE_SHA256[:12]}",
                "canon": canon,
                "clause": identifier,
                "latin_text": value,
                "source_witness": {
                    "source_url": SOURCE_URL,
                    "source_sha256": SOURCE_SHA256,
                    "pdf_page_start_zero_based": PAGE_RANGE.start + bisect.bisect_right(starts, absolute_start) - 1,
                    "pdf_page_end_zero_based": PAGE_RANGE.start + bisect.bisect_right(starts, absolute_end - 1) - 1,
                    "ocr_text_coordinate": "concatenated_PyMuPDF_page_text",
                    "ocr_clause_start": absolute_start,
                    "ocr_clause_end": absolute_end,
                    "canon_pdf_page_start_zero_based": first_page,
                    "canon_pdf_page_end_zero_based": last_page,
                    "canon_extracted_text_sha256": digest(raw_canon),
                    "ocr_clause_fragment_sha256": digest(raw_piece),
                    "visual_correction": ({"ocr_normalized_clause_sha256": correction[0],
                        "replacement_from": correction[1], "replacement_to": correction[2]}
                        if correction else None),
                    **({"editorial_correction": {
                        "ocr_normalized_clause_sha256": editorial[0],
                        "replacement_from": editorial[1], "replacement_to": editorial[2],
                        **EDITORIAL_CORROBORATION[(canon, identifier)],
                    }} if editorial else {}),
                    "normalized_clause_sha256": digest(value),
                    "clause_text_sha256": digest(value),
                },
                "source_transcription_status": (
                    "OCR_clause_from_pinned_1983_AAS;_agent_visual_collation_complete;_independent_review_pending"
                    if collated_hash else (
                        "OCR_clause_from_pinned_1983_AAS;_editorial_normalization;_distinct_authoritative_printed_edition_collated;_original_AAS_print_verification_pending"
                        if editorial else "OCR_clause_from_pinned_1983_AAS;_visual_collation_pending"
                    )
                ),
                "agent_visual_collation": ({"pdf_page_zero_based": PAGE_RANGE.start +
                    bisect.bisect_right(starts, absolute_start) - 1,
                    "printed_page": PAGE_RANGE.start +
                    bisect.bisect_right(starts, absolute_start) - 31,
                    "date": AGENT_VISUAL_COLLATION_DATES.get(
                        (canon, identifier), "2026-12-19"),
                    "normalized_clause_sha256": collated_hash,
                    "limit": "Agent visual comparison of the pinned PDF; independent transcription and canonical review pending"}
                    if collated_hash else None),
                "english_text": None,
                "english_language_status": "historical_English_translation_unavailable",
            })
    if len({r["stable_id"] for r in rows}) != len(rows):
        raise ValueError("Duplicate historical clause identity")
    output = {
        "scope": "Original 1983 Book VI, not the live revised Code HTML",
        "source_url": SOURCE_URL,
        "source_sha256": SOURCE_SHA256,
        "extraction_limit": "AAS OCR and paragraph/item splitting; independent source and canonical review pending",
        "agent_visually_collated_clause_count": len(AGENT_VISUALLY_COLLATED),
        "editorially_normalized_unverified_original_clause_count": len(EDITORIALLY_NORMALIZED_TEXT),
        "canon_count": len(headers),
        "clause_count": len(rows),
        "clauses": rows,
    }
    OUT.write_text(json.dumps(output, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return output


if __name__ == "__main__":
    result = build()
    print({k: result[k] for k in ("canon_count", "clause_count", "source_sha256")})
