"""Extract elaborated Stage 4 definitions and cross-canon theorems from Lean."""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys_path = str(ROOT / "tools")
import sys
if sys_path not in sys.path:
    sys.path.insert(0, sys_path)
from audit import declarations


def generate_source() -> tuple[Path, list[dict]]:
    paths = sorted((ROOT / "CanonLaw/Stage4").glob("*.lean"))
    decls, _ = declarations([p.resolve() for p in paths])
    defs = [d for d in decls if d["kind"] == "def"]
    imports = "\n".join(f"import CanonLaw.Stage4.{p.stem}" for p in paths)
    names = ",\n".join(f'  `{d["name"]}' for d in defs)
    book7_coverage = json.loads((ROOT / "review/stage4/book7-coverage.json").read_text(encoding="utf-8-sig"))
    book7_rows = [p for p in book7_coverage.get("provisions", [])
                  if p.get("mathematical_formalization") == "complete"]
    book7_modules = sorted({ROOT / module for p in book7_rows
        for module in (p.get("mapping_modules") or ([p["lean_module"]] if p.get("lean_module") else []))})
    book7_decls, _ = declarations([p.resolve() for p in book7_modules])
    by_module_short = {}
    for d in book7_decls:
        if d["kind"] == "theorem":
            by_module_short.setdefault((d["file"], d["name"].rsplit(".", 1)[-1]), []).append(d["name"])
    book7_names = set()
    unresolved = []
    for p in book7_rows:
        paths = [(ROOT / module).resolve().relative_to(ROOT).as_posix()
            for module in (p.get("mapping_modules") or ([p["lean_module"]] if p.get("lean_module") else []))]
        for short in p.get("lean_declarations", []):
            found = sorted({name for path in paths for name in by_module_short.get((path, short), [])})
            book7_names.update(found)
            if not found:
                unresolved.append({"stable_id": p.get("stable_id"), "canon": p.get("canon"),
                    "clause": p.get("clause"), "modules": paths, "declaration": short})
    integration_registry = json.loads(
        (ROOT / "review/stage7/integration-registry.json").read_text(encoding="utf-8")
    )
    integration_rows = [row for row in integration_registry.get("existing_cross_canon_integrations", [])
        if row.get("kind") == "theorem" and row.get("status") == "integrated"
        and row.get("endpoint_validation", {}).get("valid")]
    integration_names = sorted({row["declaration"] for row in integration_rows})
    integration_files = sorted({row["file"] for row in integration_rows})
    mapping_path = HERE / "results/definition-mappings.json"
    current = json.loads(mapping_path.read_text(encoding="utf-8")) if mapping_path.exists() else {}
    missing_names = {r.get("declaration") for r in current.get("provision_mappings", [])
        if r.get("status") == "no_elaborated_definition_export" and r.get("declaration")}
    declaration_inventory = {d["name"]: d for d in decls + book7_decls}
    missing_export_audit = [{"name": n,
        "inventory_kind": declaration_inventory.get(n, {}).get("kind", "not_found_in_linked_modules"),
        "file": declaration_inventory.get(n, {}).get("file"),
        "line": declaration_inventory.get(n, {}).get("line"),
        "export_reason": "not among extracted Prop-valued Stage4 definitions or linked source theorem types"}
        for n in sorted(missing_names)]
    stage4_theorem_set = {d["name"] for d in decls if d["kind"] == "theorem"}
    from mapping import all_provisions, provision_declarations, all_claimed_declarations
    by_file_short = {}
    by_short = {}
    for d in decls:
        by_file_short.setdefault((d["file"], d["name"].rsplit(".", 1)[-1]), []).append(d)
        by_short.setdefault(d["name"].rsplit(".", 1)[-1], []).append(d)
    stage4_candidates = [p for p in all_provisions()
        if p["stage8_book"] < 7 and p.get("mathematical_formalization") in {
            "complete", "complete_relative_to_local_witness"}]
    stage4_theorem_names = set()
    stage4_constructor_names = set()
    inductive_names = {d["name"] for d in decls if d["kind"] == "inductive"}
    for p in stage4_candidates:
        for name in provision_declarations(p, by_file_short, include_theorems=True, by_short=by_short):
            if name in stage4_theorem_set: stage4_theorem_names.add(name)
        for claim in all_claimed_declarations(p):
            if claim.rsplit(".", 1)[0] in inductive_names:
                stage4_constructor_names.add(claim)
    stage4_theorem_names.update(stage4_constructor_names)
    stage4_theorem_names = sorted(stage4_theorem_names)
    missing_unresolved = sorted(missing_names - stage4_theorem_set)
    book7_imports = "\n".join("import " + p.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".")
        for p in book7_modules)
    book7_name_text = ",\n".join(f'  `{n}' for n in sorted(book7_names))
    stage4_theorem_text = ",\n".join(f'  `{n}' for n in stage4_theorem_names)
    integration_imports = "\n".join("import " + Path(p).with_suffix("").as_posix().replace("/", ".")
        for p in integration_files)
    integration_name_text = ",\n".join(f'  `{n}' for n in integration_names)
    template = (HERE / "LeanExtractTemplate.lean.in").read_text(encoding="utf-8")
    source = (template.replace("@STAGE4_IMPORTS@", imports).replace("@STAGE4_DECLARATIONS@", names)
        .replace("@BOOKVII_IMPORTS@", book7_imports).replace("@BOOKVII_THEOREM_NAMES@", book7_name_text)
        .replace("@STAGE4_THEOREM_NAMES@", stage4_theorem_text)
        .replace("@INTEGRATION_IMPORTS@", integration_imports)
        .replace("@INTEGRATION_THEOREM_NAMES@", integration_name_text))
    generated = HERE / "generated/ExtractDefinitions.lean"
    generated.parent.mkdir(parents=True, exist_ok=True)
    generated.write_text(source, encoding="utf-8")
    (HERE / "results/book7-link-audit.json").write_text(json.dumps({
        "coverage_rows": len(book7_rows), "unique_theorem_declarations": len(book7_names),
        "modules": [p.relative_to(ROOT).as_posix() for p in book7_modules],
        "unresolved_links": unresolved}, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    (HERE / "results/stage4-theorem-link-audit.json").write_text(json.dumps({
        "requested_missing_exports": len(missing_names),
        "declaration_inventory": missing_export_audit,
        "inventory_kind_counts": {k: sum(x["inventory_kind"] == k for x in missing_export_audit)
            for k in sorted({x["inventory_kind"] for x in missing_export_audit})},
        "completed_stage4_provision_rows": len(stage4_candidates),
        "linked_theorem_declarations": stage4_theorem_names,
        "linked_theorem_count": len(stage4_theorem_names),
        "linked_constructor_declarations": sorted(stage4_constructor_names),
        "linked_constructor_count": len(stage4_constructor_names),
        "unresolved_or_non_theorem_declarations": missing_unresolved},
        ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    import hashlib
    (HERE / "results/cross-canon-link-audit.json").write_text(json.dumps({
        "stage7_registry_sha256": hashlib.sha256(
            (ROOT / "review/stage7/integration-registry.json").read_bytes()).hexdigest(),
        "integrated_exact_theorem_rows": len(integration_rows),
        "unique_theorem_declarations": integration_names,
        "unique_theorem_count": len(integration_names),
        "modules": integration_files,
        "all_endpoints_passed_registry_validation": all(
            row.get("endpoint_validation", {}).get("valid") for row in integration_rows),
        "kernel_correspondence_verified": False,
    }, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return generated, defs


def extract(timeout: int = 600) -> dict:
    generated, definitions = generate_source()
    proc = subprocess.run(["lake", "env", "lean", str(generated.relative_to(ROOT))],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
    if proc.returncode:
        raise RuntimeError("Lean Stage 4 definition extraction failed:\n" +
                           (proc.stdout + proc.stderr)[-10000:])
    output = HERE / "results/lean-definitions.json"
    records = json.loads(output.read_text(encoding="utf-8"))
    book7_records = json.loads((HERE / "results/book7-lean-theorems.json").read_text(encoding="utf-8"))
    stage4_theorem_records = json.loads((HERE / "results/stage4-linked-theorems.json").read_text(encoding="utf-8"))
    integration_theorem_records = json.loads((HERE / "results/cross-canon-linked-theorems.json").read_text(encoding="utf-8"))
    return {"source_declarations": len(definitions), "prop_valued_definitions": len(records),
            "book7_theorem_type_records": len(book7_records),
            "stage4_linked_theorem_type_records": len(stage4_theorem_records),
            "cross_canon_linked_theorem_type_records": len(integration_theorem_records),
            "lean_environment": "elaborated declaration values", "extractor_sha256": __import__("hashlib").sha256(generated.read_bytes()).hexdigest(),
            "records": records}


if __name__ == "__main__":
    result = extract()
    print(json.dumps({k: v for k, v in result.items() if k != "records"}, indent=2))
