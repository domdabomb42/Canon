"""Cache and parse the Vatican's Latin and English 1983 Code editions.

The HTML is a source edition, not a verified consolidation of later law.
Run from the repository root: python tools/ingest.py [--offline].
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import time
from pathlib import Path
from urllib.parse import urldefrag, urljoin

import requests
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
RAW = ROOT / "data" / "raw"
OUT = ROOT / "data" / "processed"
BASE = "https://www.vatican.va/archive/cod-iuris-canonici/"
INDEX = {language: BASE + f"cic_index_{language}.html" for language in ("la", "en")}
CANON = re.compile(r"^Can\.\s*(\d+[A-Za-z]?)\b[\s.\-—–]*", re.I)
PARAGRAPH = re.compile(r"(?:^|\s)§\s*(\d+)\s*[.]")
ITEM = re.compile(r"(?:^|\s)(\d+)\s*[°/]\s*")
REF = re.compile(r"\b(?:cann?\.|canons?|canonis|canonum|canone|canonibus)\s*(\d{1,4}[A-Za-z]?)(?:\s*[-–—]\s*(\d{1,4}[A-Za-z]?))?(?:\s*§\s*(\d+))?", re.I)


def cached_get(url: str, offline: bool = False) -> tuple[bytes, str]:
    RAW.mkdir(parents=True, exist_ok=True)
    name = hashlib.sha256(url.encode()).hexdigest()[:16] + ".html"
    path = RAW / name
    if not path.exists():
        if offline:
            raise FileNotFoundError(f"Missing cached source: {url}")
        response = requests.get(url, timeout=45, headers={"User-Agent": "LeanCanon research corpus builder/0.1"})
        response.raise_for_status()
        path.write_bytes(response.content)
        time.sleep(0.15)
    return path.read_bytes(), str(path.relative_to(ROOT)).replace("\\", "/")


def soup_for(data: bytes) -> BeautifulSoup:
    # Vatican pages declare ISO-8859-1 but contain some Windows-1252 bytes.
    return BeautifulSoup(data.decode("windows-1252", errors="replace"), "html.parser")


def normalize(value: str) -> str:
    return re.sub(r"\s+", " ", value.replace("\xa0", " ")).strip()


def source_links(index: BeautifulSoup, language: str) -> list[dict]:
    result = []
    seen = set()
    for anchor in index.find_all("a", href=True):
        url = urldefrag(urljoin(INDEX[language], anchor["href"]))[0]
        if not (url.startswith(BASE) and url.endswith(".html")):
            continue
        filename = url.rsplit("/", 1)[-1]
        if language == "la" and not re.fullmatch(r"cic_liber(?:I|II|III|IV|V|VI|VII)_la\.html", filename):
            continue
        if language == "en" and not re.fullmatch(r"cic_lib\d+-cann\d+-\d+_en\.html", filename):
            continue
        if url not in seen:
            seen.add(url)
            result.append({"url": url, "index_heading": normalize(anchor.get_text(" ", strip=True))})
    return result


def parse_canons(data: bytes, url: str) -> dict[str, dict]:
    soup = soup_for(data)
    range_match = re.search(r"cann(\d+)-(\d+)_en", url)
    if range_match:
        lower, upper = map(int, range_match.groups())
    else:
        roman = re.search(r"cic_liber(I|II|III|IV|V|VI|VII)_la", url).group(1)
        bounds = {"I": (1, 203), "II": (204, 746), "III": (747, 833), "IV": (834, 1253), "V": (1254, 1310), "VI": (1311, 1399), "VII": (1400, 1752)}
        lower, upper = bounds[roman]
    # Scan text delimiters, because some pages embed several canons in one p
    # and revised Book VI uses div/span blocks instead of p elements.
    body = normalize(soup.get_text(" ", strip=True))
    markers = list(re.finditer(r"\bCan\.\s*(\d{1,4})\b\s*(n)?\s*:?[\s—–-]*", body))
    candidates: dict[str, list[dict]] = {}
    for i, marker in enumerate(markers):
        identifier = marker.group(1)
        if not lower <= int(identifier) <= upper:
            continue
        end = markers[i + 1].start() if i + 1 < len(markers) else len(body)
        content = body[marker.end():end].strip(" :—–- ")
        content = re.split(r"\s+(?:TITULUS|TITLE|CAPUT|CHAPTER|PARS|PART|SECTIO|SECTION)\s+(?:[IVX]+|\d+)\b", content, maxsplit=1)[0]
        content = re.split(r"\s+(?:_{4,}|\(cann\.\s*\d+[-–]\d+\)\s+cf:|\(\s*Apostolic Letter|\[\s*Apostolic Letter|\[\s*Cf\.)", content, maxsplit=1, flags=re.I)[0]
        if content:
            candidates.setdefault(identifier, []).append({"text": content, "marked_new": bool(marker.group(2))})

    def english_score(text: str) -> int:
        words = re.findall(r"[a-z]+", text.lower())
        english = {"the", "and", "of", "to", "shall", "must", "are", "is", "with", "from", "person", "church", "those", "an", "a", "for", "may", "can", "one"}
        latin = {"quae", "qui", "quod", "autem", "sunt", "atque", "eius", "est", "sive", "ecclesiae", "episcopi", "dioecesani", "quisque", "territorio", "instituta", "vitae", "consecratae", "decreto", "possunt", "licentia", "sedis", "apostolicae", "sodalis", "dimitti", "debet", "delicta", "canonum", "praescripta"}
        return sum(word in english for word in words) - sum(word in latin for word in words)

    output = {}
    for identifier, variants in candidates.items():
        if range_match:
            eligible = [v for v in variants if english_score(v["text"]) >= 0
                        and not v["text"].startswith(("Apostolic Letter", "Cf. cf:", "Cf:"))]
            chosen = max(eligible, key=lambda v: (v["marked_new"], english_score(v["text"]))) if eligible else None
        else:
            chosen = next((v for v in variants if v["marked_new"]), variants[0])
        output[identifier] = {"text": chosen["text"] if chosen else None,
                              "selected_marked_new": chosen["marked_new"] if chosen else False,
                              "variants": variants,
                              "selection_status": "english_translation_found" if chosen and range_match else
                                  "latin_source_found" if chosen else "no_english_translation_in_page"}
    return output


def split_clauses(text: str) -> list[dict]:
    boundaries = []
    last_number = 0
    for match in PARAGRAPH.finditer(text):
        number = int(match.group(1))
        preceding = text[:match.start()].rstrip()
        at_clause_boundary = not preceding or preceding[-1] in ".!?"
        if number == last_number + 1 or (number > last_number and at_clause_boundary):
            boundaries.append(match)
            last_number = number
    if not boundaries:
        return [{"id": "main", "text": text}]
    output = []
    if text[:boundaries[0].start()].strip(" —–-."):
        output.append({"id": "preamble", "text": text[:boundaries[0].start()].strip()})
    for i, boundary in enumerate(boundaries):
        end = boundaries[i + 1].start() if i + 1 < len(boundaries) else len(text)
        content = text[boundary.end():end].strip()
        paragraph_id = "p" + boundary.group(1)
        items = list(ITEM.finditer(content))
        if items:
            prefix = content[:items[0].start()].strip()
            if prefix:
                output.append({"id": paragraph_id, "text": prefix})
            for j, item in enumerate(items):
                item_end = items[j + 1].start() if j + 1 < len(items) else len(content)
                output.append({"id": paragraph_id + "i" + item.group(1), "text": content[item.end():item_end].strip()})
        else:
            output.append({"id": paragraph_id, "text": content})
    return output


def refs(text: str) -> list[dict]:
    found = []
    for match in REF.finditer(text):
        start, end, paragraph = match.groups()
        if end and int(re.sub("[A-Za-z]", "", end)) - int(re.sub("[A-Za-z]", "", start)) <= 30:
            targets = [str(n) for n in range(int(start), int(end) + 1)] if start.isdigit() and end.isdigit() else [start, end]
        else:
            targets = [start]
        for target in targets:
            found.append({"target": target, "paragraph": paragraph, "surface": match.group(0)})
    return found


def amendment_index(index: BeautifulSoup) -> list[dict]:
    keywords = ("moto proprio", "motu proprio", "apostolic constitution", "ad tuendam fidem", "pascite gregem")
    output = []
    for a in index.find_all("a", href=True):
        label = normalize(a.parent.get_text(" ", strip=True)) if a.parent else ""
        if any(word in label.lower() for word in keywords):
            url = urljoin(INDEX["en"], a["href"])
            if url.startswith("http") and not any(x["url"] == url for x in output):
                output.append({"label": label[:300], "url": url, "status": "listed_only_not_applied"})
    return output


def build(offline: bool) -> dict:
    indexes = {lang: soup_for(cached_get(url, offline)[0]) for lang, url in INDEX.items()}
    editions = {}
    source_manifest = []
    for lang in ("la", "en"):
        edition = {}
        for link in source_links(indexes[lang], lang):
            raw, cache = cached_get(link["url"], offline)
            parsed = parse_canons(raw, link["url"])
            source_manifest.append({**link, "language": lang, "cache": cache, "sha256": hashlib.sha256(raw).hexdigest(), "canons": len(parsed)})
            for canon, parsed_canon in parsed.items():
                if canon in edition:
                    raise ValueError(f"Duplicate canon {canon}, {lang}: {link['url']}")
                edition[canon] = {**parsed_canon, "url": link["url"], "heading": link["index_heading"]}
        editions[lang] = edition
    all_ids = sorted(set(editions["la"]) | set(editions["en"]), key=lambda s: (int(re.match(r"\d+", s).group()), s))
    canons = []
    for identifier in all_ids:
        number = int(re.match(r"\d+", identifier).group())
        book = 1 if number <= 203 else 2 if number <= 746 else 3 if number <= 833 else 4 if number <= 1253 else 5 if number <= 1310 else 6 if number <= 1399 else 7
        latin, english = editions["la"].get(identifier), editions["en"].get(identifier)
        clauses = split_clauses(latin["text"] if latin and latin["text"] else english["text"])
        en_clauses = {c["id"]: c["text"] for c in split_clauses(english["text"])} if english and english["text"] else {}
        for clause in clauses:
            clause["english_text"] = en_clauses.get(clause["id"])
            clause["status"] = "structural_only"
        translation_status = ("unavailable_in_source_page" if not english or not english["text"] else
                              "earlier_version_English" if latin["selected_marked_new"] and not english["selected_marked_new"] else
                              "unverified_against_current_law")
        canons.append({"id": identifier, "book": book, "latin": latin, "english": english,
                       "english_translation_status": translation_status,
                       "clauses": clauses, "references": refs(latin["text"] if latin and latin["text"] else english["text"]),
                       "version_status": "source_edition_unverified_as_current"})
    corpus = {"snapshot_requested": "2026-12-10", "snapshot_verified": False,
              "source_edition_note": "Vatican online Latin and English editions; amendments are indexed separately and have not been reconciled into a law-in-force consolidation.",
              "canons": canons}
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "corpus.json").write_text(json.dumps(corpus, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    (OUT / "sources.json").write_text(json.dumps(source_manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    (ROOT / "data" / "amendments").mkdir(parents=True, exist_ok=True)
    (ROOT / "data" / "amendments" / "index.json").write_text(json.dumps(amendment_index(indexes["en"]), ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return {"latin": len(editions["la"]), "english": len(editions["en"]), "union": len(canons), "source_pages": len(source_manifest)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--offline", action="store_true")
    print(json.dumps(build(parser.parse_args().offline), indent=2))
