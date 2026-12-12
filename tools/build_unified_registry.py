"""Unified source, candidate semantics and Lean audit registry."""

import json
import hashlib
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

def load(path):
    return json.loads(
        (ROOT / path).read_text(encoding="utf-8")
    )

def fingerprint(text):
    if text is None:
        return None
    return hashlib.sha256(text.encode("utf-8")).hexdigest()

def build():
    legacy = load("data/formalization_registry.json")
    ledger = load("review/provision-ledger.json")
    index = load("review/semantic-index.json")
    inventory = load(
        "data/processed/reconciled-candidate-inventory.json"
    )
    proof = load("results/proof_dependencies.json")
    amendments = load("data/amendments/ledger.json")

    assert proof["lean_exit_code"] == 0
    assert not proof["violations"]

    allowed = set(proof["allowed_foundational_axioms"])
    assert allowed <= {"propext"}

    declarations = defaultdict(list)

    for d in proof["declarations"]:
        name = d["name"].rsplit(".", 1)[-1]
        declarations[d["file"], name].append(d)

    def audited_declaration(file, name):
        matches = declarations[file, name]
        assert len(matches) == 1, (file, name, matches)

        d = matches[0]
        axioms = d["axiom_dependencies"]
        assert axioms is not None
        assert set(axioms) <= allowed

        return {
            "name": d["name"],
            "kind": d["kind"],
            "file": file,
            "line": d["line"],
            "axiom_dependencies": axioms,
            "mechanically_audited": True
        }

    sources = {}

    for c in inventory["canons"]:
        for q in c["clauses"]:
            key = (int(c["id"]), q["id"])
            assert key not in sources
            sources[key] = q

    mappings = {
        (r["canon"], r["provision"]): r
        for r in ledger
    }

    assert len(mappings) == len(ledger)
    assert set(sources) == set(mappings)

    affected = defaultdict(list)

    for instrument in amendments["reviewed_instruments"]:
        for n in instrument["affected_cic_canons"]:
            affected[n].append(instrument["id"])

    legacy_links = defaultdict(list)

    for fragment in legacy["fragments"]:
        key = (
            int(fragment["canon"]),
            fragment["source_provision"]
        )
        legacy_links[key].append(fragment["id"])

        for name in fragment["declarations"]:
            audited_declaration(fragment["lean_file"], name)

    provisions = []

    for key, row in sorted(mappings.items()):
        n, p = key
        source = sources[key]

        assert row["source_linkage_status"].startswith("explicit_")
        assert row["candidate_rules"]

        linked = [
            audited_declaration(row["semantic_module"], name)
            for name in row["candidate_rules"]
        ]

        lt = source.get("latin_text")
        et = source.get("english_text")

        provisions.append({
            "id": f"CIC:{n}:{p}",
            "canon": n,
            "provision": p,

            "source": {
                "latin_sha256": fingerprint(lt),
                "english_sha256": fingerprint(et),
                "latin_url": (
                    source.get("latin_source_url", row["latin_url"])
                    if lt else None
                ),
                "english_url": (
                    source.get("english_source_url", row["english_url"])
                    if et else None
                ),
                "alignment_status": source.get("alignment_status"),
                "registered_version_id": source.get("source_version_id"),
                "registered_version_comparison": source.get("registered_version_comparison"),
                "known_amendment_instruments": affected[n],
                "version_certified": False
            },

            "formalization": {
                "declarations": linked,
                "legacy_fragment_ids": legacy_links[key],
                "mapping_status": row["source_linkage_status"],
                "review_note": row["review_note"],
                "all_linked_declarations_audited": True,
                "semantic_completeness_certified": False,
                "legal_review_approved": False
            },

            "review_status": "pending_exhaustive_legal_review"
        })

    generated = []

    for record in index:
        file = record["lean_file"]

        defs = [
            audited_declaration(file, name)
            for name in record["definitions"]
        ]

        thms = [
            audited_declaration(file, name)
            for name in record["theorems"]
        ]

        generated.append({
            "canon": record["canon"],
            "lean_file": file,
            "definitions": defs,
            "theorems": thms,
            "rules": record["rules"],
            "legal_review_approved": False
        })

    metrics = {
        "candidate_canons": len({
            r["canon"] for r in provisions
        }),
        "candidate_provisions": len(provisions),
        "explicitly_mapped_provisions": len(provisions),
        "provisions_with_all_linked_declarations_audited": len(provisions),
        "generated_candidate_definitions": sum(
            len(r["definitions"]) for r in generated
        ),
        "generated_candidate_theorems": sum(
            len(r["theorems"]) for r in generated
        ),
        "audited_project_declarations": proof["declaration_count"],
        "audited_project_theorems": proof["theorem_count"],
        "legacy_fragments": len(legacy["fragments"]),
        "provisions_with_registered_amendment_selection": sum(
            bool(r["source"]["registered_version_id"])
            for r in provisions
        ),
        "provisions_with_registered_version_comparison": sum(
            bool(r['source']['registered_version_comparison']) for r in provisions
        ),
        "fully_certified_provisions": 0,
        "fully_certified_canons": 0
    }

    output = {
        "schema_version": 1,
        "scope": (
            "Scoped candidate inventory and audited declarations. "
            "Not a certified legislative consolidation."
        ),
        "metrics": metrics,
        "legacy_registry": legacy,
        "provisions": provisions,
        "generated_semantics": generated
    }

    (ROOT / "results/unified_formalization_registry.json").write_text(
        json.dumps(output, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8"
    )

    print(json.dumps(metrics, indent=2))
    return metrics

if __name__ == "__main__":
    build()
