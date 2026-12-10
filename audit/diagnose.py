"""Independent read-only corpus diagnostics; no production regeneration."""
import ast
import collections
import hashlib
import json
import re
import sys
from pathlib import Path
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "audit"
corpus_path = ROOT / "data/processed/corpus.json"
corpus_text = corpus_path.read_text(encoding="utf-8")
corpus = json.loads(corpus_text)
canons = corpus["canons"]
by_id = {int(c["id"]): c for c in canons}
sources = json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))
source_map = {s["url"]: s for s in sources}


def dump(name, obj):
    (OUT / name).write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


locations = {}
lean_records = {}
for p in sorted((ROOT / "CanonLaw").glob("Book*/Generated.lean")):
    for line_number, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
        m = re.match(r"\s*\{ number := (\d+), book := (\d+), latin := (\"(?:\\.|[^\"\\])*\")", line)
        if m:
            n = int(m[1])
            lean_records[n] = {"file": p.relative_to(ROOT).as_posix(), "line": line_number, "latin": json.loads(m[3]), "book": int(m[2])}
for c in canons:
    n = int(c["id"])
    match = re.search(r'"id": "' + str(n) + r'",', corpus_text)
    locations[str(n)] = {"corpus_line": corpus_text.count("\n", 0, match.start()) + 1, "lean_file": lean_records[n]["file"], "lean_line": lean_records[n]["line"]}
dump("canon_locations.json", locations)

scan = []
for c in canons:
    n = int(c["id"])
    latin = c["latin"]["text"]
    english = c["english"]["text"]
    ordinals = re.findall(r"(?<!\w)(\d+)\s*[°º]", latin)
    ordinal_clause_ids = [q["id"] for q in c["clauses"] if re.search(r"i\d+$", q["id"])]
    record = {
        "canon": n,
        "book": c["book"],
        "latin_length": len(latin),
        "english_length": len(english) if english else None,
        "lean_latin_equals_json": lean_records[n]["latin"] == latin,
        "stored_clause_count": len(c["clauses"]),
        "stored_clause_ids": [q["id"] for q in c["clauses"]],
        "ordinal_surface_count": len(ordinals),
        "ordinal_clause_count": len(ordinal_clause_ids),
        "has_masculine_ordinal": "º" in latin,
        "ordinal_text_without_any_item_clause": bool(ordinals) and not ordinal_clause_ids,
        "paragraph_citation_in_unparagraphized_canon": not latin.startswith("§") and any(q["id"] != "main" for q in c["clauses"]),
        "source_note_tokens": [token for token in ["Motu Proprio", "Motu proprio", "Cf:", "cf:", "Earlier version", "Original version", "Rescriptum", "indicates that", "TITULUS", "CAPUT", "Art."] if token in latin or (english and token in english)],
        "null_english_clause_count": sum(q["english_text"] is None for q in c["clauses"]),
        "english_status": c["english_translation_status"],
        "latin_variant_count": len(c["latin"]["variants"]),
        "english_variant_count": len(c["english"]["variants"]),
    }
    scan.append(record)
dump("corpus_scan.json", scan)

findings = json.loads((ROOT / "results/candidates.json").read_text(encoding="utf-8"))
references = json.loads((ROOT / "results/references.json").read_text(encoding="utf-8"))
edges = {(int(r["source"]), int(r["target"])) for r in references}
nodes = set(by_id)
# Independent Kosaraju SCC, distinct from production Tarjan implementation.
graph = {n: set() for n in nodes}
reverse = {n: set() for n in nodes}
for a, b in edges:
    if b in nodes:
        graph[a].add(b)
        reverse[b].add(a)
visited = set()
order = []
def dfs(n):
    visited.add(n)
    for m in sorted(graph[n]):
        if m not in visited:
            dfs(m)
    order.append(n)
for n in sorted(nodes):
    if n not in visited:
        dfs(n)
visited = set()
components = []
for n in reversed(order):
    if n in visited:
        continue
    stack = [n]
    group = []
    visited.add(n)
    while stack:
        a = stack.pop()
        group.append(a)
        for b in reverse[a]:
            if b not in visited:
                visited.add(b)
                stack.append(b)
    components.append(sorted(group))
cycles = sorted(g for g in components if len(g) > 1 or (g[0], g[0]) in edges)
dump("independent_graph.json", {"vertices": len(nodes), "edges": len(edges), "components": len(components), "cycles": cycles})

sample = sorted({97, 111, 112, 199, 202, 230, 288, 295, 296, 579, 694, 695, 699, 700, 721, 833, 868, 1116, 1331, 1336, 1671, 1683} | {int(n) for f in findings for n in f["canons"]})
dump("selected_canons.json", [{"canon": n, **by_id[n]} for n in sample])
details = []
for n in [111, 112, 230, 699, 700, 721]:
    c = by_id[n]
    for language in ["latin", "english"]:
        row = source_map[c[language]["url"]]
        raw = (ROOT / row["cache"]).read_bytes()
        soup = BeautifulSoup(raw, "html.parser")
        # Preserve block boundaries for diagnostic context; do not use the production parser.
        blocks = [re.sub(r"\s+", " ", node.get_text(" ", strip=True)) for node in soup.find_all(["p", "div"])]
        matches = [b for b in blocks if re.search(r"\bCan\.\s*" + str(n) + r"\b", b) and len(b) < 9000]
        details.append({"canon": n, "language": language, "source": row["url"], "blocks": matches})
dump("source_block_diagnostics.json", details)
summary = {
    "ids": len(by_id), "ids_contiguous": sorted(by_id) == list(range(1, 1753)),
    "latin_nonempty": sum(bool(c["latin"]["text"]) for c in canons),
    "english_nonempty": sum(bool(c["english"]["text"]) for c in canons),
    "clause_records": sum(len(c["clauses"]) for c in canons),
    "all_lean_latin_equals_json": all(r["lean_latin_equals_json"] for r in scan),
    "canons_ordinal_text_no_item_clauses": [r["canon"] for r in scan if r["ordinal_text_without_any_item_clause"]],
    "canons_masculine_ordinal": [r["canon"] for r in scan if r["has_masculine_ordinal"]],
    "canons_preamble_suspects": [r["canon"] for r in scan if r["paragraph_citation_in_unparagraphized_canon"]],
    "source_note_canons": [r["canon"] for r in scan if r["source_note_tokens"]],
    "null_english_clauses": sum(r["null_english_clause_count"] for r in scan),
    "finding_categories": dict(collections.Counter(f["category"] for f in findings)),
    "book_counts": dict(collections.Counter(c["book"] for c in canons)),
}
dump("independent_counts.json", summary)
print(json.dumps(summary, indent=2))
