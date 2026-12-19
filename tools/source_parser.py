"""Extract source witnesses without treating an editorial note as a canon boundary.

Offsets address the whitespace-normalized page text. Raw HTML is never rewritten.
"""
from __future__ import annotations

import re
from bs4 import BeautifulSoup

CANON_HEADER = re.compile(r"(?<!\w)(?:Can|Ca)\.\s*(\d{1,4})(?!\d)\s*(n)?\s*:?[\s—–-]*")
HEADING = re.compile(r"\b(TITULUS|TITLE|CAPUT|CHAPTER|PARS|PART|SECTIO|SECTION|Art\.)\s+([IVXLC]+|\d+)\b\s*(?:[.\-—–])?\s*")
ANNOTATION = re.compile(r"\[[^\[\]]{0,1200}\]")
FOOTER = re.compile(r"(?:_{8,}|\*\s*\*\s*\*|\(\s*n\s*:\s*indicates that|\(\s*cann\.\s*\d+\s*[-–]\s*\d+\s*\)\s*cf:)", re.I)
RESCRIPT = re.compile(r"\bRescriptum ex Audientia Sanctissimi\b", re.I)
EDITORIAL_SUFFIX = re.compile(r"\bCf\.\s+Apostolic Letter\b", re.I)
ENGLISH_WORDS = frozenset("the and of to shall must are is with from person church those an a for may can one who which right member superior bishop".split())
LATIN_WORDS = frozenset("quae qui quod autem sunt atque eius est sive ecclesiae episcopi dioecesani quisque territorio instituta vitae consecratae decreto possunt licentia sedis apostolicae sodalis dimitti debet delicta canonum praescripta".split())


def normalize(value: str) -> str:
    return re.sub(r"\s+", " ", value.replace("\xa0", " ")).strip()


def language_score(text: str) -> int:
    words = re.findall(r"[a-z]+", text.lower())
    return sum(w in ENGLISH_WORDS for w in words) - sum(w in LATIN_WORDS for w in words)


def heading_state(body: str, position: int) -> dict[str, str]:
    # Headings are retained separately; no inferred legal hierarchy is invented.
    state: dict[str, str] = {}
    levels = ('part', 'section', 'title', 'chapter', 'article')
    for match in HEADING.finditer(body, 0, position):
        key = match[1].upper().rstrip('.')
        if key in {"TITLE", "TITULUS"}: key = "title"
        elif key in {"CHAPTER", "CAPUT"}: key = "chapter"
        elif key in {"PART", "PARS"}: key = "part"
        elif key in {"SECTION", "SECTIO"}: key = "section"
        else: key = "article"
        for lower in levels[levels.index(key)+1:]:
            state.pop(lower, None)
        tail = body[match.start():min(match.end()+75, position)]
        next_header = CANON_HEADER.search(tail, match.end()-match.start())
        if next_header:
            tail = tail[:next_header.start()]
        state[key] = normalize(tail)
    return state


def candidates(data: bytes, lower: int, upper: int, language: str) -> dict[str, list[dict]]:
    soup = BeautifulSoup(data.decode("windows-1252", errors="replace"), "html.parser")
    body = normalize(soup.get_text(" ", strip=True))
    headers = []
    for m in CANON_HEADER.finditer(body):
        if not lower <= int(m[1]) <= upper:
            continue
        after = body[m.end():m.end()+75].lstrip()
        before = body[max(0,m.start()-25):m.start()]
        # Canon 1439 contains a capitalized inline reference
        # to Canon 1423, not a new canon heading.
        if (language == "en" and m[1] == "1423"
                and re.search(r"\bof\s*$", before, re.I)
                and after.startswith(",")):
            continue

        # A note such as "For Can. 111 and Can. 112" is not a canon header.
        if re.match(r"\s*(?:and\b|et\b|: Cf\.|: cf:)", after, re.I) or re.search(r"\b(?:For|pro)\s*$", before, re.I):
            continue
        headers.append(m)
    out: dict[str, list[dict]] = {}
    for i,m in enumerate(headers):
        end = headers[i+1].start() if i+1<len(headers) else len(body)
        raw = body[m.end():end]
        editorial_suffix = EDITORIAL_SUFFIX.search(raw)
        excluded_suffix = normalize(raw[editorial_suffix.start():]) if editorial_suffix else None
        if editorial_suffix:
            raw = raw[:editorial_suffix.start()]
        rescript = RESCRIPT.search(raw)
        excluded_rescript = bool(rescript and rescript.start()>0)
        if rescript and rescript.start()>0:
            raw = raw[:rescript.start()]
        heading = HEADING.search(raw)
        # The next title/chapter/article begins after this canon, not inside it.
        if heading and heading.start()>0 and (heading.start()<80 or raw[heading.start()-1] in '.!? '):
            raw = raw[:heading.start()]
        footer = FOOTER.search(raw)
        if footer: raw = raw[:footer.start()]
        notes = [normalize(x) for x in ANNOTATION.findall(raw)]
        if excluded_suffix:
            notes.append(excluded_suffix)
        if excluded_rescript:
            notes.append('Subsequent Rescriptum ex Audientia Sanctissimi excluded from canon witness; retained in locked raw page')
        text = normalize(ANNOTATION.sub(" ",raw)).strip(' :—–-')
        text = re.sub(r'(§\s*\d+\s*[.:])\s*n\b\s*',r'\1 ',text)
        text = re.sub(r'(?<=\.)\s+n\s+(?=§\s*\d+\s*[.:])',' ',text)
        if not text: continue
        context=body[max(0,m.start()-75):m.start()].lower()
        version_hint = ('earlier' if re.search(r'\[(?:earlier|original) version\]\s*$',context) else
                        'marked_new' if m[2] else 'unmarked')
        editorial = bool(re.match(r'(?:Rescriptum ex|Apostolic Letter|Lettera Apostolica|Cf\.|cf:)',text,re.I))
        score = language_score(text)
        witness = {'text':text,'marked_new':bool(m[2]),'version_hint':version_hint,
                   'source_span':{'start':m.start(),'end':m.end()+len(raw),'coordinate':'normalized_page_text'},
                   'hierarchy':heading_state(body,m.start()),'editorial_notes':notes,
                   'language_evidence':'latin_or_mixed' if language=='en' and score<0 else 'language_unverified',
                   'editorial_not_canon':editorial}
        out.setdefault(m[1],[]).append(witness)
    return out


def select(variants: list[dict], language: str, canon: str | None = None) -> dict:
    eligible = [v for v in variants if not v['editorial_not_canon']]
    if language == 'en':
        # The English web edition sometimes prints a new Latin witness and an old
        # English one. Never call a Latin block an English translation.
        english = [v for v in eligible if language_score(v['text']) >= 0]
        eligible = english or eligible
    # Completeness of one canon witness outranks a stray later same-number
    # editorial or historical fragment (notably canon 699 §2).
    chosen = max(eligible, key=lambda v:(len(set(re.findall(r'§\s*(\d+)\b',v['text']))),
                                         v['version_hint']=='marked_new',len(v['text']))) if eligible else None
    # The consolidated English page retains an earlier c.1685 text under the
    # Documentary Process heading after the revised text under the Briefer Process heading.
    heading_selected = []
    if language == 'en' and str(canon) == '1685':
        heading_selected = [v for v in eligible if
            'briefer matrimonial process before the bishop' in
                v.get('hierarchy', {}).get('article', '').lower()]
    if len(heading_selected) == 1:
        chosen = heading_selected[0]
    return {'text':chosen['text'] if chosen else None,
            'selected_marked_new':chosen['marked_new'] if chosen else False,
            'selected_variant':variants.index(chosen) if chosen else None,
            'selection_basis':('source_heading_identifies_revised_canon' if len(heading_selected) == 1
                               else 'completeness_version_hint_and_length'),
            'variants':variants,
            'selection_status':('selected_page_witness' if chosen else 'no_witness'),
            'witness_language_status':('mixed_or_untranslated' if chosen and language=='en' and language_score(chosen['text'])<0 else 'language_unverified'),
            'version_status':chosen['version_hint'] if chosen else 'unavailable',
            'source_span':chosen['source_span'] if chosen else None,
            'hierarchy':chosen['hierarchy'] if chosen else {}}
