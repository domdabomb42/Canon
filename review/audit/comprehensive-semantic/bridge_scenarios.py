"""Execute the 30 frozen bridge questions on the final Lean/Stage 8 artifacts."""
from __future__ import annotations

import hashlib
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

from bridge_scenario_expectations import FAMILIES

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from research.stage8 import engine
from research.stage8.analyze import adapt_registries


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def ident(name):
    return f'⟨"comprehensive-{name}"⟩'


def bit(index):
    return f"b.getD {index} false"


def create_lean():
    modules = [
        "FaithfulSupportIntegration", "FinanceFunctionIntegration", "PiousTrustExecutionIntegration",
        "TeachingNormsIntegration", "UniversityNormsIntegration", "ConfirmationRegisterIntegration",
    ]
    lines = [f"import CanonLaw.Stage7.{module}" for module in modules]

    def wrapper(name, module, structure, fields, expression):
        namespace = f"CanonLaw.Stage7.{module}"
        assignments = "\n".join(f"    {field} := {value}" for field, value in fields.items())
        lines.append(f"def comprehensive_{name} (b : List Bool) : Bool :=\n"
                     f"  let c : {namespace}.{structure} := {{\n{assignments}\n  }}\n"
                     f"  {expression.format(ns=namespace)}")

    wrapper("bishop_support", modules[0], "FaithfulSupportCase", {
        "bishop": ident("bishop"), "faithfulPerson": ident("person"), "diocese": ident("diocese"),
        "admonitionEvent": ident("admonition"), "isDiocesanBishop": bit(0), "isFaithful": bit(1),
        "ownResourcesRelevant": bit(2),
    }, "{ns}.BishopAdmonitionDutyByCanon1261 c && {ns}.FaithfulSupportDutyByCanon222 c")
    wrapper("finance_delegation", modules[1], "FinanceFunctionCase", {
        "bishop": ident("bishop"), "financeOfficer": ident("officer"), "juridicPerson": ident("public-person"),
        "administrationEvent": ident("appointment"), "diocesanBishop": bit(0), "appointedFinanceOfficer": bit(1),
        "vigilanceFunctionSpecified": "false", "appointmentFunctionSpecified": bit(2),
        "publicPersonSubjectToOrdinary": bit(3), "noOwnAdministrators": bit(4),
    }, "{ns}.AppointmentDelegationByCanon1278 c && {ns}.AppointmentDutyByCanon1279 c")
    wrapper("trust_execution", modules[2], "PiousTrustCase", {
        "ordinary": ident("ordinary"), "disposition": ident("trust"), "oversightEvent": ident("oversight"),
        "isCompetentOrdinary": bit(0), "isPiousTrust": bit(1),
    }, "{ns}.TrustSafeguardDutyByCanon1302 c && {ns}.ExecutionOversightDutyByCanon1301 c")
    wrapper("lay_preaching", modules[3], "LayHomilyCase", {
        "preaching": ident("preaching"), "layPerson": bit(0), "churchOrOratory": bit(1),
        "necessityOrAdvantage": bit(2), "conferenceNorms": bit(3), "permission": bit(4),
        "isHomily": bit(5), "priestOrDeacon": "false",
    }, "{ns}.LayPreachingByCanon766 c")
    wrapper("extended_mandate", modules[4], "UniversityNormsCase", {
        "institution": ident("university"), "teacher": ident("teacher"), "reviewEvent": ident("teaching"),
        "ecclesiasticalUniversityOrFaculty": bit(0), "teacherAtInstitution": bit(1),
        "lacksRequiredQualities": "false", "competentStatutoryAuthority": "true",
        "scientificCompetence": "true", "pedagogicalCompetence": "true", "soundDoctrine": "true",
        "uprightLife": "true", "teachesTheology": bit(1), "diocesanBishop": "false",
        "inBishopsTerritory": "false", "parishEstablished": "false", "priestStablyDesignated": "false",
    }, "{ns}.TheologyMandateDutyByCanons818And812 c")
    wrapper("confirmation_record", modules[5], "ConfirmationRegisterCase", {
        "canon895Subject": ident("confirmed"), "canon535RecordedSubject": ident("confirmed"),
        "canon895ConfirmationEvent": ident("confirmation"), "canon535RecordedEvent": ident("confirmation"),
        "canon895BaptismParish": ident("baptism-parish"), "canon535RegisterParish": ident("baptism-parish"),
        "confirmationRecorded": bit(1), "baptismParishIdentified": bit(2), "baptismRegisterAvailable": bit(3),
    }, "{ns}.NoticeForBaptismAnnotationByCanon895 c && {ns}.BaptismStatusEntryDutyByCanon535 c")
    for name, family in FAMILIES.items():
        width = len(family["inputs"])
        lines.append(f'#eval IO.println ("BRIDGE|{name}|" ++ toString ((List.range {2**width}).map '
                     f'(fun n => comprehensive_{name} ((List.range {width}).map (fun i => n / 2^i % 2 == 1)))))')
    target = HERE / "BridgeScenarios.lean"
    target.write_text("\n\n".join(lines) + "\n", encoding="utf-8")
    return target


def truth_table_formula(names, table):
    terms = []
    for index, value in enumerate(table):
        if value:
            terms.append({"and": [{"var": name} if index // 2**position % 2 else {"not": [{"var": name}]}
                                  for position, name in enumerate(names)]})
    return {"or": terms}


def production_grounding(case, imported_rules, mappings):
    """Use the production-imported schema constraints with explicit same-case facts.

    The importer intentionally leaves every opaque atom ungrounded. Here a
    synthetic case supplies structure projections and same-object identities,
    and joins repeated Boolean expressions by explicit equalities. Bridge
    conclusions are query variables and never supplied as facts.
    """
    configurations = {
        "bishop_support": ("FaithfulSupportIntegration", "FaithfulSupportCase",
                           ["BishopAdmonitionDutyByCanon1261", "FaithfulSupportDutyByCanon222"],
                           {"isDiocesanBishop": "diocesan_bishop", "isFaithful": "faithful",
                            "ownResourcesRelevant": "own_resources"}),
        "finance_delegation": ("FinanceFunctionIntegration", "FinanceFunctionCase",
                               ["AppointmentDelegationByCanon1278", "AppointmentDutyByCanon1279"],
                               {"diocesanBishop": "diocesan_bishop", "appointedFinanceOfficer": "finance_officer",
                                "appointmentFunctionSpecified": "appointment_entrusted",
                                "publicPersonSubjectToOrdinary": "subject_public_person",
                                "noOwnAdministrators": "no_own_administrators", "vigilanceFunctionSpecified": False}),
        "trust_execution": ("PiousTrustExecutionIntegration", "PiousTrustCase",
                            ["TrustSafeguardDutyByCanon1302", "ExecutionOversightDutyByCanon1301"],
                            {"isCompetentOrdinary": "competent_ordinary", "isPiousTrust": "pious_trust"}),
        "lay_preaching": ("TeachingNormsIntegration", "LayHomilyCase", ["LayPreachingByCanon766"],
                          {"layPerson": "lay_person", "churchOrOratory": "church_or_oratory",
                           "necessityOrAdvantage": "necessity_or_advantage", "conferenceNorms": "conference_norms",
                           "permission": "permission", "isHomily": "homily", "priestOrDeacon": False}),
        "extended_mandate": ("UniversityNormsIntegration", "UniversityNormsCase",
                             ["TheologyMandateDutyByCanons818And812"],
                             {"ecclesiasticalUniversityOrFaculty": "ecclesiastical_university_or_faculty",
                              "teachesTheology": "teaches_theology", "teacherAtInstitution": "teaches_theology"}),
        "confirmation_record": ("ConfirmationRegisterIntegration", "ConfirmationRegisterCase",
                                ["NoticeForBaptismAnnotationByCanon895", "BaptismStatusEntryDutyByCanon535"],
                                {"confirmationRecorded": "confirmation_recorded",
                                 "baptismParishIdentified": "baptism_parish_identified",
                                 "baptismRegisterAvailable": "baptism_register_available"}),
    }
    module, structure, conclusions, fields = configurations[case["family"]]
    namespace = f"CanonLaw.Stage7.{module}."
    variables, evidence, rules = {}, [], []
    output_variables = {name: f"query_{name}" for name in conclusions}
    canonical = {namespace + name + " c": output_variables[name] for name in conclusions}

    def ground(expression, value, provenance):
        evidence.append({
            "id": f"binding-{len(evidence)}", "status": "assumed",
            "formula": {"eq": [expression, value]}, "provenance": provenance,
        })

    for rule in imported_rules:
        if not rule["source"].startswith(namespace):
            continue
        mapping = mappings.get(rule["source"])
        if not mapping:
            continue
        params = mapping.get("source", {}).get("type_text", "")
        if structure not in params:
            continue
        rules.append(rule)
        variables.update(rule["variables"])
        for atom in mapping.get("atoms", []):
            name = rule["atom_map"].get(atom["id"])
            if name is None:
                continue
            expression = " ".join(atom["lean_expression"].split())
            match = re.fullmatch(r"([\w.]+(?: c)(?: \d+)?) = (true|false)", expression)
            if match:
                term, polarity = match.groups()
                ground_name = canonical.setdefault(term, f"term_{len(canonical)}")
                variables[ground_name] = {"type": "bool"}
                val = {"var": ground_name}
                ground({"var": name}, val if polarity == "true" else {"not": [val]},
                       f"Same-case Lean Boolean equality: {expression}")
                prefix = namespace + structure + "."
                if term.startswith(prefix):
                    field = term.removeprefix(prefix).removesuffix(" c")
                    if field in fields:
                        value = fields[field]
                        if isinstance(value, str):
                            value = case["facts"][value]
                        ground(val, value, f"Frozen structure projection {field}")
            elif case["family"] == "confirmation_record":
                equality = re.fullmatch(r"([\w.]+) c = ([\w.]+) c", expression)
                pairs = {
                    ("canon895Subject", "canon535RecordedSubject"),
                    ("canon895ConfirmationEvent", "canon535RecordedEvent"),
                    ("canon895BaptismParish", "canon535RegisterParish"),
                }
                if equality and tuple(part.rsplit(".", 1)[-1] for part in equality.groups()) in pairs:
                    ground({"var": name}, True, "Frozen same-person, same-event and same-parish identity")
    variables.update({name: {"type": "bool"} for name in output_variables.values()})
    query = {"and": [{"var": name} for name in output_variables.values()]}
    result = engine.solve({"id": case["id"] + "-production", "variables": variables, "rules": rules,
                           "evidence": evidence}, query)
    if result["solver_status"] != "sat":
        disposition = "inconsistent_or_unknown"
    elif result["query"]["negation_satisfiable"] == "unsat":
        disposition = "entailed"
    elif result["query"]["satisfiable"] == "unsat":
        disposition = "refuted"
    else:
        disposition = "undetermined"
    return {
        "disposition": disposition,
        "schema_ids": [rule["id"] for rule in rules],
        "binding_evidence": evidence,
        "query": query,
        "result": result,
    }


def run(baseline_smoke=False):
    expectations = HERE / "bridge-scenario-expectations.json"
    cases = read(expectations)
    assert len(cases) == 30
    lean = create_lean()
    process = subprocess.run(["lake", "env", "lean", "-j", "1", str(lean)], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8", errors="replace")
    (HERE / "bridge-lean-execution.log").write_text(process.stdout + process.stderr, encoding="utf-8")
    process.check_returncode()
    tables = {}
    for line in process.stdout.splitlines():
        if line.startswith("BRIDGE|"):
            _, name, encoded = line.split("|", 2)
            tables[name] = json.loads(encoded)
    assert set(tables) == set(FAMILIES)
    registry, adapters = adapt_registries()
    mappings = {row["declaration"]: row for row in read(ROOT / "research/stage8/results/stage7-mappings.json")["mappings"]}
    output = []
    for case in cases:
        name = case["family"]
        names = FAMILIES[name]["inputs"]
        index = sum(int(case["facts"][key]) * 2**i for i, key in enumerate(names))
        table = tables[name]
        actual = table[index]
        variables = {key: {"type": "bool"} for key in names}
        evidence = [{"id": key, "status": "assumed", "formula": {"eq": [{"var": key}, fact]},
                     "provenance": "Frozen synthetic scenario input"} for key, fact in case["facts"].items()]
        result = engine.solve({"id": case["id"], "variables": variables, "evidence": evidence, "rules": []},
                              truth_table_formula(names, table))
        model_result = result["query"]["negation_satisfiable"] == "unsat"
        assert result["solver_status"] == "sat" and model_result == actual
        canon_set = set(case["canons"])
        imported = [rule for rule in adapters["stage7_solver_rules"]
                    if {rule["source_canon"], rule["target_canon"]} <= canon_set]
        grounded = production_grounding(case, imported, mappings)
        output.append({
            **case, "lean_result": actual, "solver_result": model_result,
            "semantic_agreement": actual == case["expected"], "mathematical_agreement": model_result == actual,
            "stage5_witnesses": [row for row in adapters["stage5_provisions"] if row["canon"] in canon_set],
            "production_imported_schema_ids": [rule["id"] for rule in imported],
            "solver_adapter": "Exhaustive Boolean evaluation of the actual Lean bridge; independent of the source expectation.",
            "production_schema_inference": grounded,
            "solver_witness": result, "legal_conclusion": None,
        })
    report = {
        "scenario_expectations_sha256": hashlib.sha256(expectations.read_bytes()).hexdigest(),
        "scenarios_executed": len(output), "lean_valuations": sum(len(table) for table in tables.values()),
        "source_matches": sum(row["semantic_agreement"] for row in output),
        "source_mismatches": sum(not row["semantic_agreement"] for row in output),
        "mathematical_matches": sum(row["mathematical_agreement"] for row in output),
        "stage7_import_status": registry["stage7"]["status"],
        "production_schema_dispositions": {
            status: sum(row["production_schema_inference"]["disposition"] == status for row in output)
            for status in ("entailed", "refuted", "undetermined", "inconsistent_or_unknown")
        },
        "production_schema_source_matches": sum(
            row["production_schema_inference"]["disposition"] == ("entailed" if row["expected"] else "refuted")
            for row in output
        ),
        "production_schema_source_mismatches": sum(
            row["production_schema_inference"]["disposition"] == ("refuted" if row["expected"] else "entailed")
            for row in output
        ),
        "production_importer_end_to_end_certified": False,
        "legal_conclusions": 0, "records": output,
    }
    report["baseline_smoke_only"] = baseline_smoke
    result_name = "bridge-baseline-smoke-results.json" if baseline_smoke else "bridge-scenario-results.json"
    (HERE / result_name).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print({key: value for key, value in report.items() if key != "records"})


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--baseline-smoke", action="store_true")
    run(parser.parse_args().baseline_smoke)
