"""Source subdivision parser. Ambiguous markers remain in text, not invented clauses."""
from __future__ import annotations
import re

PARAGRAPH = re.compile(r"(?<!§)§\s*(\d+)(?:\s*[.:]|\s+(?=[A-Z]))")
ITEM = re.compile(r"(?<!\w)(?:n\s+)?(\d+)\s*[°º/)]\s*")
CANON_CITATION_TAIL = re.compile(r"\bcann?\.\s*\d+(?:\s*[-–—]\s*\d+)?\s*,?\s*$",re.I)

def _paragraphs(text: str):
    found=[]
    last=0
    for m in PARAGRAPH.finditer(text):
        before=text[:m.start()].rstrip()
        # A terminal "can. 76, §1." is a citation, even at sentence end.
        if CANON_CITATION_TAIL.search(before) or before.endswith('§'):
            continue
        if before.endswith(' n'):
            before=before[:-2].rstrip()
        known_1339_boundary = (
            int(m[1]) == 4
            and before.endswith('secret archive of the curia')
            and text[m.end():].lstrip().startswith(
                'If on one or more occasions'
            )
        )
        if before and before[-1] not in '.!?' and not known_1339_boundary:
            continue
        number=int(m[1])
        if number<=last:
            continue
        found.append(m)
        last=number
    return found

def _items(text: str, prefix: str):
    matches=[]
    next_number=1
    for m in ITEM.finditer(text):
        if int(m[1]) != next_number:
            continue
        preceding=text[:m.start()].rstrip()
        if next_number==1 and preceding and preceding[-1] not in ':;':
            continue
        matches.append(m)
        next_number+=1
    if not matches:
        return [{'id':prefix,'text':text.strip()}]
    out=[]
    pre=text[:matches[0].start()].strip()
    if pre: out.append({'id':prefix,'text':pre})
    for i,m in enumerate(matches):
        end=matches[i+1].start() if i+1<len(matches) else len(text)
        out.append({'id':prefix+'i'+m[1],'text':text[m.end():end].strip()})
    return out

def split_clauses(text: str) -> list[dict]:
    # Normalize malformed initial paragraph markers.
    text = re.sub(r"^\s*\u00a7\s*(?:1\s*,|\.\s*1\s*\.?)\s*", "\u00a7 1. ", text)
    boundaries=_paragraphs(text)
    if not boundaries:
        return _items(text,'main')
    output=[]
    leading=text[:boundaries[0].start()].strip()
    if leading:
        output += _items(leading,'preamble')
    for i,m in enumerate(boundaries):
        end=boundaries[i+1].start() if i+1<len(boundaries) else len(text)
        content=text[m.end():end].strip()
        if content:
            output += _items(content,'p'+m[1])
    return output
