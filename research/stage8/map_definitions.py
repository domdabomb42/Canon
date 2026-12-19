"""Rebuild Stage 4 mappings and verify their generated Lean certificates."""
from __future__ import annotations

import json
import argparse
import subprocess
from pathlib import Path

try:
    from .mapping import HERE, RESULTS, build_mappings, certificate_text
except ImportError:
    from mapping import HERE, RESULTS, build_mappings, certificate_text


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify-existing", action="store_true",
        help="recompile the current generated certificate file without rerunning Z3")
    parser.add_argument("--refresh-certificates", action="store_true",
        help="rerender saved mappings with current proof templates and compile; retain checks of unchanged solver IR")
    args = parser.parse_args()
    if args.verify_existing or args.refresh_certificates:
        result = json.loads((RESULTS / "definition-mappings.json").read_text(encoding="utf-8"))
    else:
        result = build_mappings(compile_solver=True)
    certificate_path = HERE / "generated/LeanCorrespondenceCertificates.lean"
    if args.refresh_certificates:
        refreshed = [certificate_text(m) for m in result["definition_mappings"]]
        if any(proof is None for proof in refreshed):
            raise RuntimeError("an existing mapping no longer has a renderable certificate; rebuild mappings")
        for mapping, proof in zip(result["definition_mappings"], refreshed):
            mapping["lean_certificate"] = proof
        modules = sorted({m["declaration_inventory"]["file"] for m in result["definition_mappings"]})
        imports = "import CanonLaw.Stage4.CollegialVoting\n" + "\n".join(
            "import " + p.removesuffix(".lean").replace("/", ".") for p in modules)
        certificate_path.write_text(imports + "\n\n" + "\n\n".join(refreshed) + "\n", encoding="utf-8")
    log_path = RESULTS / "lean-correspondence-compile.log"
    proc = subprocess.run(
        ["lake", "env", "lean", str(certificate_path)],
        cwd=HERE.parents[1], capture_output=True, text=True, encoding="utf-8",
    )
    log_path.write_text(proc.stdout + proc.stderr, encoding="utf-8")
    mappings = result["definition_mappings"]
    verified = len([m for m in mappings if m.get("lean_certificate")]) if proc.returncode == 0 else 0
    for mapping in mappings:
        if mapping.get("lean_certificate") and proc.returncode == 0:
            mapping["proof_correspondence"] = "lean_kernel_verified"
        elif mapping.get("lean_certificate"):
            mapping["proof_correspondence"] = "certificate_compile_failed"
        else:
            mapping["proof_correspondence"] = "abstained_no_certificate"
    by_id = {m["mapping_id"]: m for m in mappings}
    for row in result.get("provision_mappings", []):
        if row.get("mapping_id") in by_id:
            row["proof_correspondence"] = by_id[row["mapping_id"]]["proof_correspondence"]
    result["coverage"]["lean_compilation"] = "passed" if proc.returncode == 0 else "failed"
    result["coverage"]["lean_verified_correspondence_certificates"] = verified
    result["coverage"]["solver_sat_checked_definition_mappings"] = sum(
        m.get("solver_check", {}).get("status") == "sat" for m in mappings
    )
    result["coverage"]["solver_unsat_definition_mappings"] = sum(
        m.get("solver_check", {}).get("status") == "unsat" for m in mappings
    )
    result["coverage"]["lean_verified_numeric_translation_certificates"] = (
        sum("numeric_threshold" in m.get("logical_features", []) and bool(m.get("lean_certificate")) for m in mappings)
        if proc.returncode == 0 else 0
    )
    result["coverage"]["proof_verification"] = (
        "Lean kernel compilation of generated certificates; does not verify source transcription or legal interpretation"
    )
    for book in result["coverage"]["per_book"].values():
        book["lean_verified_correspondence_certificates"] = book["proof_candidates"] if proc.returncode == 0 else 0
    (RESULTS / "definition-mappings.json").write_text(
        json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    (RESULTS / "mapping-coverage.json").write_text(
        json.dumps(result["coverage"], ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps({k: result["coverage"][k] for k in (
        "extracted_prop_definitions", "mapped_definitions", "rendered_lean_correspondence_certificates",
        "lean_compilation", "lean_verified_correspondence_certificates",
        "lean_verified_numeric_translation_certificates", "numeric_threshold_definition_mappings",
        "solver_sat_checked_definition_mappings", "abstained_declarations")}, indent=2))
    return proc.returncode


if __name__ == "__main__":
    raise SystemExit(main())
