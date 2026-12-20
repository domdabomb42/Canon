"""List Stage 7 endpoints suitable for a fresh source-linked scenario set."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def read(path):
    return json.loads((ROOT / path).read_text(encoding="utf-8-sig"))


data = read("research/stage8/results/stage7-mappings.json")
manifest = read("research/spot-check-v3/sample-manifest.json")
prior = read("research/spot-check-v2/end-to-end-results.json")
old = {r.get("declaration") for r in prior.get("new_scenarios", {}).get("records", [])}
sampled = {r.get("mapping_id") for stage in (manifest.get("stage7") or {}).values()
           if isinstance(stage, list) for r in stage}
for mapping in data.get("mappings", []):
    refs = [r for r in mapping.get("stage7_dependency_refs", []) if isinstance(r, dict)]
    links = [link for ref in refs for link in ref.get("stage4_clause_links", [])]
    if not refs or mapping.get("mapping_id") not in sampled:
        continue
    print(json.dumps({"declaration": mapping.get("declaration"),
                      "mapping_id": mapping.get("mapping_id"),
                      "previously_used": mapping.get("declaration") in old,
                      "dependency_count": len(refs),
                      "premise_count": len(mapping.get("solver_premises") or []),
                      "source_link_count": len(links),
                      "canons": sorted({link.get("canon") for link in links}),
                      "clauses": sorted({(link.get("canon"), link.get("clause")) for link in links}),
                      "features": mapping.get("logical_features")}, ensure_ascii=False))
