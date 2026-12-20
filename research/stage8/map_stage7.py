"""Build proof-backed Stage 7 theorem schemas for the Stage 8 solver.

Only exact integrated theorem endpoints from the current Stage 7 registry are
considered. The Lean theorem type is extracted from the elaborated environment,
translated by the existing restricted Stage 8 template, and compiled as a
correspondence certificate before a solver rule is admitted.
"""
from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path

try:
    from .engine import solve
    from .mapping import Translator, Unsupported, certificate_text
except ImportError:
    from engine import solve
    from mapping import Translator, Unsupported, certificate_text

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"
OUT = RESULTS / "stage7-mappings.json"
CERT = HERE / "generated/Stage7CorrespondenceCertificates.lean"
LOG = RESULTS / "stage7-correspondence-compile.log"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build() -> dict:
    registry_path = ROOT / "review/stage7/integration-registry.json"
    registry = json.loads(registry_path.read_text(encoding="utf-8"))
    extracted_path = RESULTS / "cross-canon-linked-theorems.json"
    extracted = json.loads(extracted_path.read_text(encoding="utf-8"))
    exact_rows = [row for row in registry.get("existing_cross_canon_integrations", [])
        if row.get("kind") == "theorem" and row.get("status") == "integrated"
        and row.get("endpoint_validation", {}).get("valid")]
    exact_by_name = {row["declaration"]: row for row in exact_rows}
    extracted_by_name = {row["name"]: row for row in extracted}
    dependency_refs: dict[str, list[dict]] = {}
    for dependency in registry.get("dependencies", []):
        if dependency.get("status") != "integrated":
            continue
        for theorem in dependency.get("integrating_theorems", []):
            dependency_refs.setdefault(theorem, []).append({
                "dependency_id": dependency["dependency_id"],
                "source_rule": dependency.get("source_rule"),
                "target_rules": dependency.get("candidate_target_rules", []),
                "source_canon": dependency.get("source_canon"),
                "target_canon": dependency.get("target_canon"),
                "stage4_clause_links": dependency.get("stage4_clause_links", []),
            })

    mappings = []
    abstentions = []
    for name, endpoint in sorted(exact_by_name.items()):
        record = extracted_by_name.get(name)
        if record is None:
            abstentions.append({"declaration": name, "reason": "missing_elaborated_theorem_type"})
            continue
        try:
            mapping = Translator(record).translate()
            certificate = certificate_text(mapping)
        except (Unsupported, KeyError, ValueError) as exc:
            abstentions.append({"declaration": name, "reason": str(exc)})
            continue
        if certificate is None:
            abstentions.append({"declaration": name, "reason": "no_renderable_correspondence_certificate"})
            continue
        file = endpoint["file"]
        source_file = ROOT / file
        mapping.update({
            "declaration_inventory": {
                "name": name,
                "kind": endpoint["kind"],
                "file": file,
                "sha256": digest(source_file),
                "endpoint_validation": endpoint["endpoint_validation"],
            },
            "stage7_dependency_refs": dependency_refs.get(name, []),
            "proof_correspondence": "certificate_generated_pending_compile",
            "lean_certificate": certificate,
            "solver_rule_role": "conditional_theorem_schema",
            "epistemic_scope": (
                "Kernel-checked translation of this theorem type under explicit opaque-atom correspondences; "
                "not source transcription, factual evidence, legal interpretation, or law-in-force certification."
            ),
        })
        try:
            check = solve({"id": mapping["mapping_id"], "variables": mapping["solver_variables"],
                "evidence": [], "rules": []}, mapping["formula"])
            mapping["solver_check"] = {
                "status": check["query"]["satisfiable"],
                "negation_status": check["query"]["negation_satisfiable"],
                "epistemic_status": "abstract theorem-schema satisfiability only; no fact is asserted",
            }
        except Exception as exc:  # retained as a mapping abstention below
            mapping["solver_check"] = {"status": "abstained", "reason": str(exc)}
        mappings.append(mapping)

    modules = sorted({mapping["declaration_inventory"]["file"] for mapping in mappings})
    imports = ["import CanonLaw.Stage4.CollegialVoting"] + [
        "import " + Path(module).with_suffix("").as_posix().replace("/", ".")
        for module in modules
    ]
    CERT.parent.mkdir(parents=True, exist_ok=True)
    CERT.write_text("\n".join(imports) + "\n\n" +
        "\n\n".join(mapping["lean_certificate"] for mapping in mappings) + "\n",
        encoding="utf-8")
    proc = subprocess.run(["lake", "env", "lean", str(CERT.relative_to(ROOT))],
        cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace")
    LOG.write_text(proc.stdout + proc.stderr, encoding="utf-8")
    if proc.returncode == 0:
        for mapping in mappings:
            mapping["proof_correspondence"] = "lean_kernel_verified"
    else:
        for mapping in mappings:
            mapping["proof_correspondence"] = "certificate_compile_failed"

    by_name = {mapping["declaration"]: mapping for mapping in mappings}
    dependency_handoff = []
    for dependency in registry.get("dependencies", []):
        if dependency.get("status") != "integrated":
            continue
        linked = [name for name in dependency.get("integrating_theorems", []) if name in exact_by_name]
        verified = [name for name in linked if name in by_name and
            by_name[name]["proof_correspondence"] == "lean_kernel_verified"]
        dependency_handoff.append({
            "dependency_id": dependency["dependency_id"],
            "status": "proof_backed_solver_schema_available" if verified else "abstained_no_compiled_schema",
            "exact_theorem_endpoints": linked,
            "kernel_verified_schemas": verified,
        })

    data = {
        "schema_version": 1,
        "generated_by": "research/stage8/map_stage7.py",
        "stage7_registry_sha256": digest(registry_path),
        "extracted_theorem_inventory_sha256": digest(extracted_path),
        "certificate_file": CERT.relative_to(ROOT).as_posix(),
        "certificate_log": LOG.relative_to(ROOT).as_posix(),
        "certificate_compilation": "passed" if proc.returncode == 0 else "failed",
        "exact_integrated_theorem_endpoints": len(exact_rows),
        "extracted_theorem_type_records": len(extracted),
        "kernel_verified_correspondence_certificates": sum(
            mapping["proof_correspondence"] == "lean_kernel_verified" for mapping in mappings),
        "abstained_theorem_endpoints": len(abstentions),
        "abstentions": abstentions,
        "proof_backed_dependency_rows": sum(
            row["status"] == "proof_backed_solver_schema_available" for row in dependency_handoff),
        "integrated_dependency_rows_considered": len(dependency_handoff),
        "dependency_handoff": dependency_handoff,
        "mappings": mappings,
        "limitations": [
            "Opaque propositions remain unconstrained until separately evidenced.",
            "Solver rules encode conditional theorem schemas, not legal facts or conclusions.",
            "No source transcription, translation, legislative applicability, or law-in-force claim is certified.",
            "Unsupported theorem types abstain and are not promoted to solver constraints.",
        ],
    }
    OUT.write_text(json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if proc.returncode != 0:
        raise RuntimeError("Stage 7 correspondence certificate compilation failed; see " +
            LOG.relative_to(ROOT).as_posix() + "\n" + (proc.stdout + proc.stderr)[-8000:])
    return data


if __name__ == "__main__":
    result = build()
    print(json.dumps({key: result[key] for key in (
        "certificate_compilation", "exact_integrated_theorem_endpoints",
        "kernel_verified_correspondence_certificates", "abstained_theorem_endpoints",
        "proof_backed_dependency_rows", "integrated_dependency_rows_considered")}, indent=2))
