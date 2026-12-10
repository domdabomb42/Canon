"""Generate the structural Lean layer from the processed corpus."""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ROMAN = ["I", "II", "III", "IV", "V", "VI", "VII"]


def lean_string(text: str) -> str:
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\r", "\\r") + '"'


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
                                    ", latin := " + lean_string(q["text"]) +
                                    ", english := " + ("some " + lean_string(q["english_text"]) if q["english_text"] is not None else "none") +
                                    ", status := .structuralOnly }" for q in c["clauses"])
                lines.append("  { number := " + c["id"] + ", book := " + str(book) +
                         ", latin := " + lean_string(c["latin"]["text"]) +
                         ", english := " + ("some " + lean_string(c["english"]["text"]) if c["english"] and c["english"]["text"] else "none") +
                         ", latinUrl := " + lean_string(c["latin"]["url"]) +
                         ", englishUrl := " + lean_string(c["english"]["url"]) +
                         ", clauses := #[" + clauses + "] },")
            lines += ["]", ""]
        chunks = [f"chunk{i}" for i in range(1, (len(rows) + 79) // 80 + 1)]
        lines += ["def canons : Array Canon := " + " ++ ".join(chunks), "", f"end CanonLaw.Book{roman}", ""]
        path = ROOT / f"CanonLaw/Book{roman}/Generated.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(lines), encoding="utf-8")
    ids = [int(c["id"]) for c in canons]
    proof = ["namespace CanonLaw.Proofs", "", "/-- Each chunk is checked against its expected consecutive canon interval. -/"]
    for chunk_index, offset in enumerate(range(0, len(ids), 80), 1):
        chunk = ids[offset:offset + 80]
        proof += [f"def idsChunk{chunk_index} : List Nat := [" + ", ".join(map(str, chunk)) + "]",
                  f"theorem idsChunk{chunk_index}_covers : idsChunk{chunk_index} = (List.range {len(chunk)}).map (· + {offset + 1}) := by",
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
            lines.append("  { sourceCanon := " + row["source"] +
                         ", target := { canon := " + row["target"] + ", paragraph := " + paragraph + " }" +
                         ", surface := " + lean_string(row["surface"]) +
                         ", sourceUrl := " + lean_string(row["source_url"]) +
                         ", language := " + lean_string(row["language"]) +
                         ", structuralCheck := " + lean_string(row["status"]) + " },")
        lines += ["]", ""]
    chunks = [f"chunk{i}" for i in range(1, (len(references) + 79) // 80 + 1)]
    lines += ["def citations : Array Citation := " + " ++ ".join(chunks), "", "end CanonLaw.References", ""]
    path = ROOT / "CanonLaw/References/Generated.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    generate()
