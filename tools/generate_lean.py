"""Generate the structural Lean layer from the processed corpus."""
from __future__ import annotations

import json
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ROMAN = ["I", "II", "III", "IV", "V", "VI", "VII"]


def lean_string(text: str) -> str:
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\r", "\\r") + '"'


def lean_option(text: str | None) -> str:
    return 'none' if text is None else 'some ' + lean_string(text)


def witness_meta(c: dict, language: str) -> str:
    edition=c[language]
    if not edition: return '#[]'
    rows=[]
    for i,v in enumerate(edition['variants']):
        span=v['source_span']
        rows.append('{ key := '+lean_string(c['id']+':'+language+':'+str(i))+
                    ', versionHint := '+lean_string(v['version_hint'])+
                    ', sourceUrl := '+lean_string(edition['url'])+
                    ', textSha256 := '+lean_string(hashlib.sha256(v['text'].encode('utf-8')).hexdigest())+
                    ', spanStart := '+str(span['start'])+', spanEnd := '+str(span['end'])+
                    ', languageStatus := '+lean_string(v['language_evidence'])+
                    ', editorial := '+('true' if v['editorial_not_canon'] else 'false')+' }')
    return '#['+', '.join(rows)+']'


def lean_list(values: list[str]) -> str:
    return '['+', '.join(lean_string(v) for v in values)+']'


def generate() -> None:
    corpus = json.loads((ROOT / "data/processed/corpus.json").read_text(encoding="utf-8"))
    canons = corpus["canons"]
    for book, roman in enumerate(ROMAN, 1):
        rows = [c for c in canons if c["book"] == book]
        lines = ["import CanonLaw.Core.Types", "", f"namespace CanonLaw.Book{roman}", "",
                 "/-- Structural transcription of a source edition. No semantic claim is implied. -/"]
        for chunk_index, offset in enumerate(range(0, len(rows), 80), 1):
            lines.append(f"def chunk{chunk_index} : Array Canon := #[")
            chunk = rows[offset:offset + 80]
            for c in chunk:
                clauses = ", ".join("{ identifier := " + lean_string(q["id"]) +
                                    ", latin := " + lean_option(q["latin_text"]) +
                                    ", english := " + lean_option(q["english_text"]) +
                                    ", alignmentStatus := " + lean_string(q['alignment_status'])+
                                    ", englishLanguageStatus := " + lean_string(q['english_language_status'])+
                                    ", status := .structuralOnly }" for q in c["clauses"])
                lines.append("  { number := " + c["id"] + ", book := " + str(book) +
                         ", latin := " + lean_string(c["latin"]["text"]) +
                         ", english := " + ("some " + lean_string(c["english"]["text"]) if c["english"] and c["english"]["text"] else "none") +
                         ", latinUrl := " + lean_string(c["latin"]["url"]) +
                         ", englishUrl := " + lean_string(c["english"]["url"]) +
                         ", clauses := #[" + clauses + "]" +
                         ", latinWitnesses := " + witness_meta(c,'latin')+
                         ", englishWitnesses := " + witness_meta(c,'english')+
                         ", latinVersionStatus := " + lean_string(c['latin']['version_status'])+
                         ", englishVersionStatus := " + lean_string(c['english']['version_status'])+
                         ", versionAssessment := " + lean_string(c['version_assessment']['relation'])+
                         ", hierarchy := " + lean_list([str(v) for v in c['hierarchy'].values()])+
                         ", candidateAmendments := " + lean_list([a['id'] for a in c['candidate_amendments']])+
                         " },")
            lines += ["]", ""]
        chunks = [f"chunk{i}" for i in range(1, (len(rows) + 79) // 80 + 1)]
        lines += ["def canons : Array Canon := " + " ++ ".join(chunks), "", f"end CanonLaw.Book{roman}", ""]
        path = ROOT / f"CanonLaw/Book{roman}/Generated.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(lines), encoding="utf-8")
    proof = [*(f'import CanonLaw.Book{roman}.Generated' for roman in ROMAN),"", "namespace CanonLaw.Proofs", "",
             "/-- These equalities inspect the generated canon arrays. They do not certify source accuracy or law. -/"]
    for book,roman in enumerate(ROMAN,1):
        rows=[c for c in canons if c['book']==book]
        for chunk_index,offset in enumerate(range(0,len(rows),80),1):
            chunk=rows[offset:offset+80]
            start=int(chunk[0]['id'])
            proof += [f"theorem book{roman}Chunk{chunk_index}_covers :",
                      f"    (CanonLaw.Book{roman}.chunk{chunk_index}.toList.map (·.number)) = (List.range {len(chunk)}).map (· + {start}) := by",
                      "  decide", ""]
    proof += ["end CanonLaw.Proofs", ""]
    path = ROOT / "CanonLaw/Proofs/Structural.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(proof), encoding="utf-8")

    references = json.loads((ROOT / "results/references.json").read_text(encoding="utf-8"))
    lines = ["import CanonLaw.Core.Types", "", "namespace CanonLaw.References", "",
             "/-- Explicit citation mentions extracted from the source editions. Check labels are provisional. -/"]
    for chunk_index, offset in enumerate(range(0, len(references), 80), 1):
        lines.append(f"def chunk{chunk_index} : Array Citation := #[")
        for row in references[offset:offset + 80]:
            if not row["target"].isdigit():
                continue
            paragraph = "some " + row["paragraph"] if row["paragraph"] else "none"
            item = "some " + row['item'] if row.get('item') else 'none'
            lines.append("  { sourceCanon := " + row["source"] +
                         ", target := { canon := " + row["target"] + ", paragraph := " + paragraph + ", item := " + item + " }" +
                         ", surface := " + lean_string(row["surface"]) +
                         ", sourceUrl := " + lean_string(row["source_url"]) +
                         ", language := " + lean_string(row["language"]) +
                         ", structuralCheck := " + lean_string(row["status"]) +
                         ", parseStatus := " + lean_string(row['parse_status']) + " },")
        lines += ["]", ""]
    chunks = [f"chunk{i}" for i in range(1, (len(references) + 79) // 80 + 1)]
    lines += ["def citations : Array Citation := " + " ++ ".join(chunks), "", "end CanonLaw.References", ""]
    path = ROOT / "CanonLaw/References/Generated.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    generate()
