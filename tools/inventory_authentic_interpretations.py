"""Inventory the official 2002 compilation as source discovery, not legal effect.

The compilation points to AAS responses. An entry becomes a modeled effect
only after its AAS text, historical version, and scope are reviewed separately.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
URL = ("https://press.vatican.va/roman_curia/pontifical_councils/intrptxt/documents/"
       "rc_pc_intrptxt_doc_20020604_interpretationes-authenticae_lt.html")
SOURCE_SHA256 = "1e7a0aaa2e36e4fc2bdfcb18032fcf09bac98269b9c75b3c2830ae2c0234264b"
CACHE = ROOT / "data/raw/instruments/interpretationes_authenticae_compilation_2002.html"
INDEX_URL = "https://www.delegumtextibus.va/content/testilegislativi/it/interpretazioni-autentiche.html"
INDEX_SHA256 = "64e19b452e1d94c7aa825d9dcf8c8230f89b59bdc9b440f2494b48ce8431a5d6"
INDEX_CACHE = ROOT / "data/raw/instruments/dlt_authentic_interpretations_index.html"
OUTPUT = ROOT / "data/amendments/authentic_interpretation_discovery_2002.json"
HEADING = re.compile(r"Can(?:n)?\.\s*[^()]{1,70}\(\s*cf\. AAS,?\s*[^)]{1,80}\)")


def digest(value: str | bytes) -> str:
    return hashlib.sha256(value.encode("utf-8") if isinstance(value, str) else value).hexdigest()


def cic_canons(heading: str) -> list[int]:
    subject = re.split(r"\(\s*cf\.", heading, maxsplit=1)[0]
    if "CCEO" in subject:
        subject = subject.split("CCEO", 1)[0].split(" et ", 1)[0]
    subject = re.sub(r"\u00a7\s*\d+", "", subject)
    numbers = [int(x) for x in re.findall(r"\d+", subject)]
    if subject.startswith("Cann.") and re.search(r"\d+\s*-\s*\d+", subject):
        if len(numbers) != 2 or numbers[1] - numbers[0] > 20:
            raise ValueError(f"Unexpected canon range: {heading}")
        return list(range(numbers[0], numbers[1] + 1))
    if subject.startswith("Cann."):
        return numbers
    return numbers[:1]


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--fetch", action="store_true", help="fetch official page if the locked cache is absent")
    args = parser.parse_args()
    if not CACHE.is_file():
        if not args.fetch:
            raise SystemExit(f"Locked compilation bytes missing: {CACHE}")
        import requests
        response = requests.get(URL, timeout=45)
        response.raise_for_status()
        if digest(response.content) != SOURCE_SHA256:
            raise SystemExit("Official compilation bytes changed; review before updating lock")
        CACHE.parent.mkdir(parents=True, exist_ok=True)
        CACHE.write_bytes(response.content)
    raw = CACHE.read_bytes()
    if digest(raw) != SOURCE_SHA256:
        raise SystemExit("Locked official compilation hash mismatch")
    page = " ".join(BeautifulSoup(raw, "html.parser").get_text(" ", strip=True).split())
    assignment = json.loads((ROOT / "review/audit/comprehensive-semantic/assignments.json").read_text(encoding="utf-8"))
    rows = []
    for match in HEADING.finditer(page):
        canons = cic_canons(match.group())
        workers = sorted({worker["worker"] for canon in canons for worker in assignment["workers"]
                          if any(stable.startswith(f"CIC:{canon}:") for stable in worker["provision_ids"])})
        if len(workers) != 1:
            raise ValueError(f"Interpretation spans unexpected worker assignments: {match.group()}")
        rows.append({
            "heading": match.group(), "heading_sha256": digest(match.group()),
            "start": match.start(), "end": match.end(),
            "affected_cic_canons": canons, "assigned_worker": workers[0],
            "aas_citation_as_compiled": re.search(r"\(\s*cf\.\s*(.*?)\)$", match.group()).group(1),
            "status": "discovered_not_yet_individually_collated_or_applied",
            "law_in_force_certified": False,
        })
    if len(rows) != 26 or len({row["heading"] for row in rows}) != len(rows):
        raise ValueError(f"Expected 26 unique direct interpretation headings; found {len(rows)}")
    if not INDEX_CACHE.is_file():
        if not args.fetch:
            raise SystemExit(f"Locked current-index bytes missing: {INDEX_CACHE}")
        import requests
        response = requests.get(INDEX_URL, timeout=45)
        response.raise_for_status()
        if digest(response.content) != INDEX_SHA256:
            raise SystemExit("Dicastery current-index bytes changed; review before updating lock")
        INDEX_CACHE.parent.mkdir(parents=True, exist_ok=True)
        INDEX_CACHE.write_bytes(response.content)
    index_raw = INDEX_CACHE.read_bytes()
    if digest(index_raw) != INDEX_SHA256:
        raise SystemExit("Locked current authentic-interpretation index hash mismatch")
    index_soup = BeautifulSoup(index_raw.decode("utf-8"), "html.parser")
    index_page = " ".join(index_soup.get_text(" ", strip=True).split())
    index_rows = []
    for heading_tag in index_soup.find_all("h3"):
        heading = " ".join(heading_tag.get_text(" ", strip=True).split())
        if not re.match(r"^Can(?:n)?\.", heading):
            continue
        canons = cic_canons(heading)
        workers = sorted({worker["worker"] for canon in canons for worker in assignment["workers"]
                          if any(stable.startswith(f"CIC:{canon}:") for stable in worker["provision_ids"])})
        if len(workers) != 1:
            raise ValueError(f"Current index entry spans unexpected worker assignments: {heading}")
        row_tag = heading_tag.find_parent("tr")
        cells = row_tag.find_all("td") if row_tag else []
        citation = " ".join(cells[2].get_text(" ", strip=True).split()) if len(cells) > 2 else ""
        heading_start = index_page.find(heading)
        if heading_start < 0:
            raise ValueError(f"Current index heading absent from normalized full page: {heading}")
        link = row_tag.find("a", href=True) if row_tag else None
        index_rows.append({
            "heading": heading, "heading_sha256": digest(heading),
            "start": heading_start, "end": heading_start + len(heading),
            "affected_cic_canons": canons, "assigned_worker": workers[0],
            "aas_citation_as_indexed": citation,
            "entry_url": link["href"] if link else None,
            "status": "discovered_not_yet_individually_collated_or_applied",
            "law_in_force_certified": False,
        })
    if len(index_rows) != 27 or len({row["heading"] for row in index_rows}) != len(index_rows):
        raise ValueError(f"Expected 27 unique current-index headings; found {len(index_rows)}")
    newer = [row for row in index_rows if 1041 in row["affected_cic_canons"]]
    if len(newer) != 1 or newer[0]["aas_citation_as_indexed"] != "AAS 108 (2016) 707":
        raise ValueError("Expected the current index's additional canon 1041 authentic interpretation")
    output = {
        "schema_version": 1, "source_url": URL, "source_sha256": SOURCE_SHA256,
        "source_cache_path": CACHE.relative_to(ROOT).as_posix(),
        "normalized_page_text_sha256": digest(page),
        "scope": "Direct AAS-cited headings in the official 2002 compilation; later interpretations require separate discovery",
        "interpretations": rows,
        "current_dicastery_index": {
            "source_url": INDEX_URL, "source_sha256": INDEX_SHA256,
            "source_cache_path": INDEX_CACHE.relative_to(ROOT).as_posix(),
            "normalized_page_text_sha256": digest(index_page),
            "capture_date": "2026-12-20",
            "interpretations": index_rows,
            "additional_since_2002_compilation": newer,
            "scope": "Current Dicastery index as captured; each AAS response must still be individually collated",
            "law_in_force_certified": False,
        },
        "legal_or_effective_date_conclusion": False,
    }
    OUTPUT.write_text(json.dumps(output, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Inventoried {len(rows)} direct authentic interpretation headings; no legal effect certified")


if __name__ == "__main__":
    main()
