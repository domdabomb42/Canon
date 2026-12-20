"""Conservative translation of elaborated Stage 4 Prop definitions to Stage 8 IR."""
from __future__ import annotations

import hashlib
import json
import re
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from typing import Any

try:
    from .engine import Unsupported, solve
except ImportError:  # direct execution from the research/stage8 directory
    from engine import Unsupported, solve

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"

LOGIC = {"And": ("and", 2), "Or": ("or", 2), "Not": ("not", 1), "Iff": ("iff", 2)}
CMP = {"LT.lt": "lt", "LE.le": "le", "GT.gt": "gt", "GE.ge": "ge",
       "Nat.lt": "lt", "Nat.le": "le"}


def app(node: dict) -> tuple[str | None, list]:
    fn = node.get("fn", {}) if node.get("tag") == "app" else {}
    return (fn.get("name") if fn.get("tag") == "const" else None,
            node.get("args", []))


def normalize(node: Any, params: dict[str, dict]) -> Any:
    if isinstance(node, list): return [normalize(x, params) for x in node]
    if not isinstance(node, dict): return node
    if node.get("tag") == "fvar" and node.get("id") in params:
        return {"tag": "param", "name": params[node["id"]]["name"]}
    return {k: normalize(v, params) for k, v in node.items()}


def has_bvar(node: Any, target: int = 0, depth: int = 0) -> bool:
    if isinstance(node, list): return any(has_bvar(x, target, depth) for x in node)
    if not isinstance(node, dict): return False
    if node.get("tag") == "bvar": return node.get("index") == target + depth
    if node.get("tag") in {"lam", "forall"}:
        return has_bvar(node.get("type"), target, depth) or has_bvar(node.get("body"), target, depth + 1)
    return any(has_bvar(v, target, depth) for v in node.values())


def contains_fvar(node: Any, ident: str) -> bool:
    if isinstance(node, list): return any(contains_fvar(x, ident) for x in node)
    if not isinstance(node, dict): return False
    if node.get("tag") == "fvar" and node.get("id") == ident: return True
    return any(contains_fvar(v, ident) for v in node.values())


def type_is_nat(node: Any) -> bool:
    return isinstance(node, dict) and node.get("tag") == "const" and node.get("name") == "Nat"


def nat_term(node: Any, params: dict[str, dict]) -> tuple[Any, dict[str, dict]]:
    if not isinstance(node, dict): raise Unsupported("malformed Nat term")
    tag = node.get("tag")
    if tag == "nat": return node["value"], {}
    if tag == "fvar":
        spec = params.get(node.get("id"))
        if not spec or not type_is_nat(spec["lean_type"]):
            raise Unsupported("Nat arithmetic depends on a non-Nat or untyped parameter")
        name = spec["solver_name"]
        return {"var": name}, {name: {"type": "nat", "origin": spec["name"]}}
    if tag == "app":
        name, args = app(node)
        if name == "OfNat.ofNat" and len(args) >= 2 and args[-2].get("tag") == "nat":
            return args[-2]["value"], {}
        if name == "Nat.succ" and args:
            n, vars_ = nat_term(args[-1], params)
            return {"add": [n, 1]}, vars_
        if name in {"HMul.hMul", "Nat.mul"} and len(args) >= 2:
            left, lv = nat_term(args[-2], params); right, rv = nat_term(args[-1], params)
            if not isinstance(left, int) and not isinstance(right, int):
                raise Unsupported("nonlinear Nat multiplication is outside the fragment")
            return {"mul": [left, right]}, {**lv, **rv}
        if name in {"HAdd.hAdd", "Nat.add"} and len(args) >= 2:
            left, lv = nat_term(args[-2], params); right, rv = nat_term(args[-1], params)
            return {"add": [left, right]}, {**lv, **rv}
        if name in {"HSub.hSub", "Nat.sub"}:
            raise Unsupported("truncated Nat subtraction is outside the linear fragment")
        if node.get("result_type") == "Nat" and node.get("pretty"):
            canonical = json.dumps(normalize(node, params), sort_keys=True, separators=(",", ":"))
            name_ = "nat_term_" + hashlib.sha256(canonical.encode()).hexdigest()[:16]
            return {"var": name_}, {name_: {"type": "nat", "origin": node["pretty"], "abstract_source_term": True}}
    raise Unsupported("Nat term contains an unsupported constructor, projection, or coercion")


def nat_lean_term(node: Any, params: dict[str, dict]) -> str:
    """Render only the Nat term constructors admitted by nat_term."""
    if node.get("tag") == "nat": return str(node["value"])
    if node.get("tag") == "fvar":
        spec = params.get(node.get("id"))
        if not spec or not type_is_nat(spec["lean_type"]): raise Unsupported("untyped Nat source variable")
        return spec["name"]
    if node.get("tag") != "app": raise Unsupported("unsupported Nat source term")
    name, args = app(node)
    if name == "OfNat.ofNat" and len(args) >= 2 and args[-2].get("tag") == "nat":
        return str(args[-2]["value"])
    if name == "Nat.succ" and args: return f"({nat_lean_term(args[-1], params)} + 1)"
    if name in {"HAdd.hAdd", "Nat.add", "HMul.hMul", "Nat.mul"} and len(args) >= 2:
        token = " + " if name in {"HAdd.hAdd", "Nat.add"} else " * "
        return f"({nat_lean_term(args[-2], params)}{token}{nat_lean_term(args[-1], params)})"
    if node.get("result_type") == "Nat" and node.get("pretty"):
        return node["pretty"]
    raise Unsupported("unsupported Nat source constructor")


class Translator:
    def __init__(self, record: dict):
        self.record = record
        self.params: dict[str, dict] = {}
        self.var_specs: dict[str, dict] = {}
        self.atoms: dict[str, dict] = {}
        self.atom_texts = list(record.get("atom_texts", []))
        self.atom_index = 0
        self.features: set[str] = set()
        self.atom_domains: set[str] = set()
        self.skeleton_atoms: dict[str, dict] = {}
        self.conditional_source_guards: list[str] = []

    def source_guard_text(self, skeleton: Any) -> str:
        def source(node):
            if isinstance(node, list): return [source(x) for x in node]
            if not isinstance(node, dict): return node
            if "var" in node:
                atom = self.atoms.get(node["var"])
                if atom is None: raise Unsupported("conditional guard lacks a source proposition")
                return {"raw": "(" + atom["lean_expression"] + ")"}
            return {key: source(value) for key, value in node.items()}
        return lean_formula(source(skeleton))

    def atom_leaf(self, node: dict, text: str | None = None) -> tuple[dict, dict]:
        if text is None:
            if self.atom_index >= len(self.atom_texts):
                raise Unsupported("Lean atom pretty-printer inventory did not align with the expression tree")
            text = self.atom_texts[self.atom_index]
        self.atom_index += 1
        canonical = json.dumps(normalize(node, self.params), sort_keys=True, separators=(",", ":"))
        atom_id = "atom_" + hashlib.sha256(canonical.encode()).hexdigest()[:16]
        if atom_id not in self.atoms:
            name, _ = app(node)
            signal = (name or "") + " " + text
            domains = []
            if re.search(r"Authority|Ordinary|competent|delegate|power", signal, re.I): domains.append("authority_relation")
            if re.search(r"PersonId|SubjectId|OfficeId|InstitutionId|\.identity|\bId\b", signal): domains.append("identity_relation")
            if re.search(r"Instant|\.tick|time|date|deadline|interval|period", signal, re.I): domains.append("temporal_relation")
            self.atom_domains.update(domains)
            self.atoms[atom_id] = {"id": atom_id, "variable": atom_id, "lean_expression": text,
                "status": "opaque_unknown_proposition", "fact_asserted": False,
                "abstraction": "uninterpreted atom; preserves repeated identical Lean subexpressions only",
                "domain_signals": domains}
            self.var_specs[atom_id] = {"type": "bool", "origin": "opaque Lean proposition; no fact asserted"}
            self.skeleton_atoms[atom_id] = {"var": atom_id}
        return {"var": atom_id}, {"var": atom_id}

    def numeric_formula(self, name: str, args: list, node: dict) -> tuple[dict, dict] | None:
        op = CMP.get(name)
        if name == "Eq" and len(args) >= 3 and type_is_nat(args[0]): op = "eq"
        if not op or len(args) < 2: return None
        try:
            left, lv = nat_term(args[-2], self.params)
            right, rv = nat_term(args[-1], self.params)
        except Unsupported:
            return self.atom_leaf(node)
        # The extractor inventories proposition leaves in traversal order;
        # a supported numeric leaf is consumed structurally rather than made
        # an opaque atom.
        if self.atom_index < len(self.atom_texts): self.atom_index += 1
        self.features.add("numeric_threshold")
        self.var_specs.update(lv); self.var_specs.update(rv)
        formula = {op: [left, right]}
        source_left, source_right = nat_lean_term(args[-2], self.params), nat_lean_term(args[-1], self.params)
        token = {"eq": "=", "lt": "<", "le": "≤", "gt": ">", "ge": "≥"}[op]
        return formula, {"raw": f"({source_left} {token} {source_right})"}

    def formula(self, node: dict) -> tuple[dict, dict]:
        if not isinstance(node, dict): raise Unsupported("non-expression node")
        tag = node.get("tag")
        if tag == "forall":
            if not node.get("domain_is_prop"):
                raise Unsupported("universal quantification over data is outside the supported fragment")
            if has_bvar(node.get("body")):
                raise Unsupported("proof-dependent forall is outside the supported fragment")
            self.features.add("conditional_requirement")
            antecedent, ante_s = self.formula(node["type"])
            consequent, cons_s = self.formula(node["body"])
            return {"implies": [antecedent, consequent]}, {"implies": [ante_s, cons_s]}
        if tag == "let": raise Unsupported("let-bound proposition is not normalized by this template")
        if tag == "const" and node.get("name") in {"True", "False"}:
            if self.atom_index < len(self.atom_texts): self.atom_index += 1
            val = node["name"] == "True"
            return val, val
        if tag == "app":
            name, args = app(node)
            if name in {"Exists", "ExistsUnique", "ExistsUniqueM"}:
                raise Unsupported("existential quantification is outside the supported fragment")
            if name == "ite":
                if len(args) != 5 or args[0].get("tag") != "sort" or args[0].get("level") != "0":
                    raise Unsupported("only nondependent proposition-valued ite is supported")
                condition, condition_s = self.formula(args[1])
                guard = self.source_guard_text(condition_s)
                if guard not in self.conditional_source_guards:
                    self.conditional_source_guards.append(guard)
                when_true, true_s = self.formula(args[3])
                when_false, false_s = self.formula(args[4])
                self.features.add("proposition_conditional")
                # Exactly the two branches of Lean's nondependent ite.
                # The Decidable argument supplies case selection, never an
                # additional legal/factual premise. Opaque inputs stay free.
                return ({"or": [{"and": [condition, when_true]},
                                {"and": [{"not": [condition]}, when_false]}]},
                        {"or": [{"and": [condition_s, true_s]},
                                {"and": [{"not": [condition_s]}, false_s]}]})
            if name in LOGIC:
                op, arity = LOGIC[name]
                if len(args) < arity: raise Unsupported(f"malformed {name} application")
                children = args[-arity:]
                translated = [self.formula(x) for x in children]
                self.features.add({"and": "conjunction", "or": "disjunction", "not": "prohibition_or_negation_candidate", "iff": "equivalence"}[op])
                return {op: [x[0] for x in translated]}, {op: [x[1] for x in translated]}
            numeric = self.numeric_formula(name or "", args, node)
            if numeric is not None: return numeric
            if name in {"ite", "dite", "Decidable.byCases", "Classical.choice"}:
                raise Unsupported(f"unsupported dependent/conditional constructor {name}")
        return self.atom_leaf(node)

    def translate(self) -> dict:
        if self.record.get("kind") == "theorem_type":
            return self.translate_theorem_type()
        node = self.record["value"]
        param_index = 0
        while node.get("tag") == "lam":
            typ = node.get("type", {})
            name = node.get("name") or f"arg{param_index}"
            solver_name = f"nat_{param_index}"
            self.params[node["fvar_id"]] = {"name": name, "lean_type": typ, "solver_name": solver_name}
            param_index += 1
            node = node["body"]
        solver_formula, skeleton = self.formula(node)
        if self.atom_index != len(self.atom_texts):
            raise Unsupported(f"atom inventory mismatch ({self.atom_index}/{len(self.atom_texts)})")
        raw = json.dumps(solver_formula, sort_keys=True, separators=(",", ":"))
        mapping_hash = hashlib.sha256((self.record["name"] + raw).encode()).hexdigest()
        name = self.record["name"]
        self.features.add("propositional_abstraction" if self.atoms else "closed_or_numeric_formula")
        for signal, feature in [(r"\bmay\b|permission|permitted", "permission_name_signal"),
                                (r"prohibit|forbid|forbidden|mustnot", "prohibition_name_signal"),
                                (r"exception|unless|contrary|alternate", "exception_name_signal"),
                                (r"office|state|transition|procedure|route", "procedural_name_signal")]:
            if re.search(signal, name, re.I): self.features.add(feature)
        lean_params = [{"name": v["name"], "fvar_id": k, "type": v["lean_type"]}
                       for k, v in self.params.items()]
        return {"declaration": name, "mapping_id": mapping_hash,
            "role": "definition", "formula": solver_formula, "lean_skeleton": skeleton,
            "lean_params": lean_params, "atoms": list(self.atoms.values()),
            "conditional_source_guards": self.conditional_source_guards,
            "solver_variables": self.var_specs, "logical_features": sorted(self.features),
            "abstract_atom_domains": sorted(self.atom_domains),
            "abstraction": "opaque propositions are unconstrained unknowns; models overapproximate the Lean interpretation",
            "source": {"lean_ast_sha256": hashlib.sha256(json.dumps(self.record["value"], sort_keys=True).encode()).hexdigest(),
                "type": self.record["type_text"], "definition": self.record["value_text"]}}

    def translate_theorem_type(self) -> dict:
        """Translate a source-linked theorem as a scenario-instantiated rule schema."""
        prop_binders, data_binders = [], []
        proof_ids = set()
        for i, binder in enumerate(self.record["binders"]):
            if binder["is_prop"]:
                prop_binders.append(binder)
                proof_ids.add(binder["id"])
            else:
                spec = {"name": binder["name"], "lean_type": binder["type"],
                        "solver_name": f"input_{i}"}
                self.params[binder["id"]] = spec
                data_binders.append(binder)
        if any(contains_fvar(self.record["body"], proof_id) for proof_id in proof_ids):
            raise Unsupported("theorem result depends on a proof value")
        for binder in prop_binders:
            if any(contains_fvar(binder["type"], proof_id) for proof_id in proof_ids):
                raise Unsupported("theorem premise depends on a proof value")
        # Atom inventory is extracted as premises first, then conclusion.
        premises = [self.formula(b["type"]) for b in prop_binders]
        body, skeleton = self.formula(self.record["body"])
        if "proposition_conditional" in self.features:
            raise Unsupported("theorem conditional schema requires a checked source-level branch bridge")
        if "numeric_threshold" in self.features:
            self.features.add("theorem_numeric_nat_int_bridge")
            if any(spec.get("abstract_source_term") for spec in self.var_specs.values()):
                self.features.add("conditional_source_nat_term_equalities")
        solver_formula, lean_skeleton = body, skeleton
        for premise, premise_skeleton in reversed(premises):
            self.features.add("conditional_requirement")
            solver_formula = {"implies": [premise, solver_formula]}
            lean_skeleton = {"implies": [premise_skeleton, lean_skeleton]}
        if self.atom_index != len(self.atom_texts):
            raise Unsupported(f"Lean atom inventory mismatch ({self.atom_index}/{len(self.atom_texts)})")
        raw = json.dumps(solver_formula, sort_keys=True, separators=(",", ":"))
        mapping_hash = hashlib.sha256((self.record["name"] + raw).encode()).hexdigest()
        self.features.add("theorem_type_rule_schema")
        self.features.add("scenario_instance_of_data_universal")
        lean_params = [{"name": b["name"], "fvar_id": b["id"], "type": b["type"],
                        "is_prop": False} for b in data_binders]
        return {"declaration": self.record["name"], "mapping_id": mapping_hash,
            "role": "source_theorem_rule_schema", "source_kind": "theorem_type",
            "formula": solver_formula, "lean_skeleton": lean_skeleton,
            "lean_params": lean_params,
            "source_binder_order": [{"id": b["id"], "name": b["name"], "is_prop": b["is_prop"]}
                                    for b in self.record["binders"]],
            "source_premises": [s for _, s in premises],
            "solver_premises": [f for f, _ in premises],
            "source_conclusion": skeleton,
            "solver_conclusion": body,
            "atoms": list(self.atoms.values()), "solver_variables": self.var_specs,
            "abstraction_premises": [{"solver_variable": name, "lean_source_term": spec["origin"],
                "kind": "Nat source-term equality required by correspondence proof",
                "fact_asserted": False, "realizability_proved": False}
                for name, spec in self.var_specs.items() if spec.get("abstract_source_term")],
            "logical_features": sorted(self.features), "abstract_atom_domains": sorted(self.atom_domains),
            "abstraction": "theorem type instantiated at free scenario inputs; opaque propositions remain uninterpreted and unconstrained",
            "source": {"type_text": self.record["type_text"], "body_text": self.record["body_text"],
                "ast_sha256": hashlib.sha256(json.dumps(self.record["body"], sort_keys=True).encode()).hexdigest()}}


def lean_type(node: Any, params: dict[str, str] | None = None) -> str:
    params = params or {}
    if not isinstance(node, dict): raise Unsupported("invalid Lean binder type")
    if node.get("tag") == "const": return node["name"]
    if node.get("tag") == "sort": return "Prop" if node.get("level") == "0" else "Type"
    if node.get("tag") == "fvar" and node.get("id") in params: return params[node["id"]]
    if node.get("tag") == "nat": return str(node["value"])
    if node.get("tag") == "forall":
        if node.get("domain_is_prop") or has_bvar(node.get("body")):
            raise Unsupported("dependent or proof-domain function binder requires a separate template")
        return f"({lean_type(node['type'], params)} → {lean_type(node['body'], params)})"
    if node.get("tag") == "app":
        name, args = app(node)
        if not name: raise Unsupported("unsupported applied binder type")
        # Preserve every elaborated argument, including implicit indices.
        # This renders a Lean source parameter type, not an SMT function or
        # datatype interpretation. Unknown fvars/bvars still fail closed;
        # the kernel checks well-typedness of the complete certificate.
        return f"(@{name} {' '.join(lean_type(arg, params) for arg in args)})"
    raise Unsupported("dependent or typeclass binder type is not certificate-renderable")


def lean_formula(node: Any) -> str:
    if isinstance(node, bool): return "True" if node else "False"
    if isinstance(node, int): return str(node)
    if not isinstance(node, dict): raise Unsupported("bad Lean skeleton")
    if "raw" in node: return node["raw"]
    if "var" in node: return node["var"]
    if "eq" in node: return f"({lean_formula(node['eq'][0])} = {lean_formula(node['eq'][1])})"
    if "and" in node: return " ∧ ".join(f"({lean_formula(x)})" for x in node["and"])
    if "or" in node: return " ∨ ".join(f"({lean_formula(x)})" for x in node["or"])
    if "not" in node: return f"¬ ({lean_formula(node['not'][0] if isinstance(node['not'], list) else node['not'])})"
    if "implies" in node: return f"({lean_formula(node['implies'][0])}) → ({lean_formula(node['implies'][1])})"
    if "iff" in node: return f"({lean_formula(node['iff'][0])}) ↔ ({lean_formula(node['iff'][1])})"
    raise Unsupported("unsupported Lean proof skeleton operator")


def solver_lean_formula(node: Any, solver_vars: dict, params: dict[str, str]) -> str:
    """Render the Z3 IR over source binders for a Lean correspondence theorem."""
    if isinstance(node, bool): return "True" if node else "False"
    if isinstance(node, int): return str(node)
    if not isinstance(node, dict): raise Unsupported("bad solver formula")
    if "var" in node:
        name = node["var"]
        spec = solver_vars.get(name)
        if not spec: raise Unsupported("solver variable has no Lean source binder")
        if spec["type"] == "nat":
            origin = spec["origin"]
            return f"({origin if origin in params.values() else name} : Int)"
        return name
    for op, token in (("add", " + "), ("mul", " * ")):
        if op in node:
            return "(" + token.join(solver_lean_formula(x, solver_vars, params) for x in node[op]) + ")"
    for op, token in (("eq", "="), ("lt", "<"), ("le", "≤"), ("gt", ">"), ("ge", "≥")):
        if op in node:
            return "(" + solver_lean_formula(node[op][0], solver_vars, params) + f" {token} " + solver_lean_formula(node[op][1], solver_vars, params) + ")"
    if "and" in node: return " ∧ ".join(f"({solver_lean_formula(x, solver_vars, params)})" for x in node["and"])
    if "or" in node: return " ∨ ".join(f"({solver_lean_formula(x, solver_vars, params)})" for x in node["or"])
    if "not" in node: return f"¬ ({solver_lean_formula(node['not'][0], solver_vars, params)})"
    if "implies" in node: return f"({solver_lean_formula(node['implies'][0], solver_vars, params)}) → ({solver_lean_formula(node['implies'][1], solver_vars, params)})"
    if "iff" in node: return f"({solver_lean_formula(node['iff'][0], solver_vars, params)}) ↔ ({solver_lean_formula(node['iff'][1], solver_vars, params)})"
    raise Unsupported("unsupported solver formula operator")


def certificate_text(mapping: dict) -> str | None:
    # `classifiedHome` has an elaborated match whose branch evidence is
    # proof-dependent. The SMT abstraction erases that evidence, so the
    # apparent branch formula is not kernel-equivalent to the source match.
    # Keep the solver abstraction but abstain on correspondence.
    if mapping["declaration"].endswith(".classifiedHome"):
        return None
    params = mapping["lean_params"]
    # Lean's pretty printer can elide proof fields inside source terms.
    # Such text is unsuitable for reconstructing a correspondence hypothesis;
    # preserve the extracted AST but abstain until full terms are exported.
    if (any("⋯" in atom["lean_expression"] for atom in mapping["atoms"]) or
            any("⋯" in spec.get("origin", "") for spec in mapping["solver_variables"].values())):
        return None
    param_names = [p["name"] for p in params]
    if any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", n) for n in param_names) or len(set(param_names)) != len(param_names):
        return None
    try:
        type_env = {p["fvar_id"]: p["name"] for p in params}
        param_lines = [f"    ({p['name']} : {lean_type(p['type'], type_env)})" for p in params]
        atoms = mapping["atoms"]
        p_names = [atom["id"] for atom in atoms]
        atom_lines = []
        for p, atom in zip(p_names, atoms):
            atom_lines.append(f"    ({p} : Prop)")
            atom_lines.append(f"    (h_{p} : {p} ↔ ({atom['lean_expression']}))")
        args = " ".join(param_names)
        at = " ".join(p_names)
        if at: at = " " + at
        lhs = f"(@{mapping['declaration']} {args})" if args else f"(@{mapping['declaration']})"
        theorem_name = "stage8_map_" + mapping["mapping_id"][:16]
        if mapping.get("source_kind") == "theorem_type":
            order = mapping.get("source_binder_order", [])
            source_param_map = {p["fvar_id"]: p["name"] for p in params}
            # The SMT variables stand for these exact Lean source terms.
            # Keep the equalities as explicit theorem hypotheses: this is
            # conditional correspondence, not a proof of realizability of
            # arbitrary independently chosen Nat values.
            nat_abstracts = sorted((name, spec) for name, spec in mapping["solver_variables"].items()
                if spec.get("type") == "nat" and spec.get("origin") not in param_names)
            abstract_lines = []
            for name, spec in nat_abstracts:
                abstract_lines.extend([f"    ({name} : Nat)", f"    (h_{name} : {name} = ({spec['origin']}))"])
            numeric_args = " ".join(param_names + [arg for name, _ in nat_abstracts for arg in [name, "h_" + name]])
            target = solver_lean_formula(mapping["formula"], mapping["solver_variables"], source_param_map)
            numeric_bridges: dict[str, str] = {}
            # Bridge each opaque scenario atom to its exact Lean proposition.
            # The generated term mirrors the Boolean connective structure; it
            # never assumes that a free atom is true.
            bridge_counter = 0

            def fresh_bridge_name() -> str:
                nonlocal bridge_counter
                bridge_counter += 1
                return f"stage8_h_{bridge_counter}"

            def bridge(source: Any, solver: Any, term: str, to_solver: bool) -> str:
                if isinstance(solver, dict) and "var" in solver:
                    atom = solver["var"]
                    source_text = source.get("var") if isinstance(source, dict) else None
                    if source_text != atom:
                        raise Unsupported("theorem bridge atom/source inventory mismatch")
                    hyp = "h_" + atom
                    return f"({hyp}.{'mpr' if to_solver else 'mp'} {term})"
                if isinstance(solver, dict) and "and" in solver and isinstance(source, dict) and "and" in source:
                    children = [bridge(s, f, f"{term}.{i+1}", to_solver)
                                for i, (s, f) in enumerate(zip(source["and"], solver["and"]))]
                    # Each bridge can be a multi-token application (numeric
                    # casts are one). Group it so it remains one constructor
                    # argument instead of becoming an extra And.intro input.
                    return "(And.intro " + " ".join("(" + child + ")" for child in children) + ")"
                if isinstance(solver, dict) and "or" in solver and isinstance(source, dict) and "or" in source:
                    if len(solver["or"]) != 2 or len(source["or"]) != 2:
                        raise Unsupported("theorem bridge supports binary disjunction only")
                    left_s, right_s = source["or"]
                    left_f, right_f = solver["or"]
                    left_h, right_h = fresh_bridge_name(), fresh_bridge_name()
                    if to_solver:
                        left = bridge(left_s, left_f, left_h, True)
                        right = bridge(right_s, right_f, right_h, True)
                        return f"(Or.elim {term} (fun {left_h} => Or.inl {left}) (fun {right_h} => Or.inr {right}))"
                    left = bridge(left_s, left_f, left_h, False)
                    right = bridge(right_s, right_f, right_h, False)
                    return f"(Or.elim {term} (fun {left_h} => Or.inl {left}) (fun {right_h} => Or.inr {right}))"
                if isinstance(solver, dict) and "not" in solver and isinstance(source, dict) and "not" in source:
                    child_s = source["not"][0]
                    child_f = solver["not"][0]
                    h = fresh_bridge_name()
                    child = bridge(child_s, child_f, h, not to_solver)
                    return f"(fun {h} => {term} {child})"
                if isinstance(solver, dict) and "implies" in solver and isinstance(source, dict) and "implies" in source:
                    sa, sc = source["implies"]
                    fa, fc = solver["implies"]
                    h = fresh_bridge_name()
                    first = bridge(sa, fa, h, not to_solver)
                    second = bridge(sc, fc, f"({term} {first})", to_solver)
                    return f"(fun {h} => {second})"
                if isinstance(solver, dict) and "iff" in solver and isinstance(source, dict) and "iff" in source:
                    sa, sc = source["iff"]
                    fa, fc = solver["iff"]
                    forward = bridge({"implies": [sa, sc]}, {"implies": [fa, fc]},
                                     f"({term}).mp", to_solver)
                    backward = bridge({"implies": [sc, sa]}, {"implies": [fc, fa]},
                                      f"({term}).mpr", to_solver)
                    return f"(Iff.intro ({forward}) ({backward}))"
                if (isinstance(source, dict) and "raw" in source and
                        isinstance(solver, dict) and len(solver) == 1 and
                        next(iter(solver)) in {"eq", "lt", "le", "gt", "ge"}):
                    source_numeric = source["raw"]
                    solver_numeric = solver_lean_formula(solver, mapping["solver_variables"], source_param_map)
                    key = hashlib.sha256((source_numeric + " <=> " + solver_numeric).encode()).hexdigest()[:16]
                    helper = "stage8_numeric_bridge_" + mapping["mapping_id"][:12] + "_" + key
                    if helper not in numeric_bridges:
                        numeric_bridges[helper] = "\n".join([
                            f"theorem {helper}", *param_lines, *abstract_lines,
                            f"    : ({source_numeric}) ↔ ({solver_numeric}) := by",
                            *[f"  subst {name}" for name, _ in nat_abstracts],
                            "  constructor <;> intro h <;> exact_mod_cast h"])
                    return f"(({helper}{(' ' + numeric_args) if numeric_args else ''}).{'mp' if to_solver else 'mpr'} ({term}))"
                if isinstance(solver, bool):
                    if solver: return term
                    return term
                raise Unsupported("theorem source/solver bridge does not support this formula shape")

            source_result = "(@" + mapping["declaration"]
            premise_index = 0
            # The extracted order includes data binders between proof
            # premises. Quantify independent data inputs in the certificate,
            # then apply the source declaration in its exact original order.
            # Dependent binder types still fail closed in lean_type above.
            for binder in order:
                if binder["is_prop"]:
                    source_pre = mapping["source_premises"][premise_index]
                    solver_pre = mapping["solver_premises"][premise_index]
                    input_prop = bridge(source_pre, solver_pre, "h_pre_" + str(premise_index), False)
                    source_result += " (" + input_prop + ")"
                    premise_index += 1
                else:
                    source_result += " " + binder["name"]
            source_result += ")"
            try:
                result_term = bridge(mapping["source_conclusion"], mapping["solver_conclusion"], source_result, True)
            except Unsupported:
                return None
            prelude = ["  intro " + " ".join("h_pre_" + str(i) for i in range(len(mapping["source_premises"]))) ] if mapping["source_premises"] else []
            proof = "  exact " + result_term
            main_theorem = "\n".join([f"theorem {theorem_name}"] + param_lines + abstract_lines + atom_lines + [
                f"    : ({target}) := by"] + prelude + [proof])
            return "\n\n".join(list(numeric_bridges.values()) + [main_theorem])
        proof = "  unfold " + mapping["declaration"] + "\n"
        hyp_names = ", ".join(f"h_{p}" for p in p_names)
        if "proposition_conditional" in mapping["logical_features"]:
            guards = mapping.get("conditional_source_guards", [])
            if not guards: return None
            splits = [f"by_cases stage8_branch_{i} : ({guard})" for i, guard in enumerate(guards)]
            proof += "  classical\n  " + " <;> ".join(splits + ["simp_all"]) + "\n"
        elif hyp_names: proof += "  simp_all <;> intros <;> (first | assumption | rfl)\n"
        else: proof += "  rfl\n"
        solver_target = solver_lean_formula(mapping["formula"], mapping["solver_variables"],
            {p["fvar_id"]: p["name"] for p in params})
        lines = [f"theorem {theorem_name}"] + param_lines + atom_lines + [
            f"    : {lhs} ↔ ({lean_formula(mapping['lean_skeleton'])}) := by", proof.rstrip()]
        if "numeric_threshold" in mapping["logical_features"]:
            cast_name = "stage8_numeric_cast_" + mapping["mapping_id"][:16]
            nat_abstracts = sorted((name, spec) for name, spec in mapping["solver_variables"].items()
                if spec.get("type") == "nat" and spec.get("origin") not in param_names)
            abstract_lines = []
            for name, spec in nat_abstracts:
                abstract_lines.extend([f"    ({name} : Nat)", f"    (h_{name} : {name} = ({spec['origin']}))"])
            cast_hyps = param_lines + atom_lines + abstract_lines
            lines.extend(["", f"theorem {cast_name}"] + cast_hyps + [
                f"    : ({lean_formula(mapping['lean_skeleton'])}) ↔ ({solver_target}) := by",
                "  first | omega | (simp_all <;> (try norm_cast) <;> intros <;> (first | assumption | rfl))"])
        return "\n".join(lines)
    except (Unsupported, KeyError):
        return None


def read_json(path: Path): return json.loads(path.read_text(encoding="utf-8-sig"))


def all_provisions() -> list[dict]:
    result = []
    for book in range(1, 8):
        path = ROOT / ("review/stage4/coverage.json" if book == 1 else f"review/stage4/book{book}-coverage.json")
        for p in read_json(path).get("provisions", []):
            result.append({**p, "stage8_book": book})
    return result


def supplementary_claims(provision: dict) -> list[str]:
    if provision.get("supplementary_authority_mapping_anchor") is True and provision.get("supplementary_authority_effect_id"):
        return provision.get("supplementary_authority_declarations", [])
    return []


def all_claimed_declarations(provision: dict) -> list[str]:
    return provision.get("lean_declarations", []) + supplementary_claims(provision)


def supplementary_link(provision: dict, declaration: str) -> dict:
    short = declaration.rsplit(".", 1)[-1]
    if any(name.rsplit(".", 1)[-1] == short for name in supplementary_claims(provision)):
        return {"mapping_relationship": "supplementary_authority_instrument",
                "supplementary_authority_effect_id": provision["supplementary_authority_effect_id"]}
    return {}


@lru_cache(maxsize=8)
def supplementary_source_reference(effect_id: str) -> dict:
    import sys
    sys.path.insert(0, str(ROOT / "tools"))
    from build_ledger import reconstruct_nontextual_source_witnesses
    effects = read_json(ROOT / "data/amendments/nontextual_effects.json")["effects"]
    effect = next(entry for entry in effects if entry["id"] == effect_id)
    reconstructed = reconstruct_nontextual_source_witnesses(effect)
    result = {"supplementary_authority_source": effect,
              "alignment_status": "supplementary_authority_source_slices_verified",
              "legislative_applicability": "not_certified"}
    for role, text_field, witness_field in (("Latin original", "latin_text", "source_witness"),
                                           ("English translation", "english_text", "translation_witness")):
        witness = next(w for w in reconstructed if w["role"] == role)
        slices = [span for span in witness["slices"] if span["role"] == "faculty"]
        text = " ".join(span["text"] for span in slices)
        result[text_field] = text
        result[witness_field] = {"source_url": witness["url"], "source_sha256": witness["sha256"],
            "coordinate": "normalized_nontextual_instrument_block_slices", "slices": slices,
            "clause_text_sha256": hashlib.sha256(text.encode("utf-8")).hexdigest()}
    return result


def provision_declarations(p: dict, by_file_short: dict, *, include_theorems: bool = False,
                          by_short: dict | None = None) -> list[str]:
    raw_paths = set(p.get("supporting_lean_modules", [])) | set(p.get("mapping_modules", []))
    if p.get("lean_module"): raw_paths.add(p["lean_module"])
    paths = set()
    for raw in raw_paths:
        if raw.endswith(".lean"): paths.add(raw.replace("\\", "/"))
        elif raw.startswith("CanonLaw."): paths.add(raw.replace(".", "/") + ".lean")
    claims = set(all_claimed_declarations(p))
    names = set()
    for path in paths:
        for c in claims:
            short = c.rsplit(".", 1)[-1]
            local = by_file_short.get((path, short), [])
            resolved = []
            for d in local:
                allowed = d["kind"] == "def" or (include_theorems and d["kind"] in {"theorem", "constructor"})
                if allowed and (d["name"] == c or d["name"].endswith("." + c)):
                    resolved.append(d)
            # Stage 4 coverage has stale/misplaced module claims in some
            # generated records. A suffix is accepted only when the exact
            # claimed basename has one globally unique declaration of an
            # allowed logical kind; ambiguous names still abstain.
            if not resolved and by_short is not None:
                unique = {d["name"]: d for d in by_short.get(short, [])
                    if d["kind"] == "def" or (include_theorems and d["kind"] in {"theorem", "constructor"})}
                if len(unique) == 1:
                    resolved.extend(unique.values())
            names.update(d["name"] for d in resolved)
    return sorted(names)


def template_classification(mapping: dict) -> list[str]: return mapping["logical_features"]


def build_mappings(*, compile_solver: bool = True) -> dict:
    records = read_json(RESULTS / "lean-definitions.json")
    stage4_theorem_records = read_json(RESULTS / "stage4-linked-theorems.json")
    book7_records = read_json(RESULTS / "book7-lean-theorems.json")
    records = records + stage4_theorem_records + book7_records
    by_name = {r["name"]: r for r in records}
    import sys
    sys.path.insert(0, str(ROOT / "tools"))
    from audit import declarations as scan_declarations
    stage4_decls, _ = scan_declarations(sorted(p.resolve() for p in (ROOT / "CanonLaw/Stage4").glob("*.lean")))
    # The declaration namespace is not a reliable source-file path (for
    # example SentenceProcedure declarations live in the SentenceProcedure
    # file under the ProceduralRules namespace). Scan the actual Book VII
    # module inventory and resolve coverage against those file paths.
    book7_files = sorted(p.resolve() for p in (ROOT / "CanonLaw/BookVII").rglob("*.lean"))
    book7_decls, _ = scan_declarations([p.resolve() for p in book7_files])
    # Stage 4 coverage sometimes links a constructor declared inside an
    # inductive. The repository audit indexes the parent inductive but not
    # its constructors. Admit only constructors explicitly exported from the
    # elaborated Lean environment and whose parent inductive is source-indexed.
    stage4_decl_by_name = {d["name"]: d for d in stage4_decls}
    stage4_constructor_decls = []
    for record in stage4_theorem_records:
        name = record.get("name", "")
        parent = name.rsplit(".", 1)[0] if "." in name else ""
        if record.get("kind") == "theorem_type" and name not in stage4_decl_by_name:
            parent_decl = stage4_decl_by_name.get(parent)
            if parent_decl and parent_decl.get("kind") == "inductive":
                stage4_constructor_decls.append({**parent_decl, "name": name, "kind": "constructor"})
    decls = stage4_decls + stage4_constructor_decls + book7_decls
    by_file_short = defaultdict(list)
    by_short = defaultdict(list)
    for d in decls:
        short = d["name"].rsplit(".", 1)[-1]
        by_file_short[(d["file"], short)].append(d)
        by_short[short].append(d)
    candidates = [p for p in all_provisions() if p.get("mathematical_formalization") in {
        "complete", "complete_relative_to_local_witness"}]
    mappings, abstentions, provision_rows = [], Counter(), []
    decl_to_provisions = defaultdict(list)
    for p in candidates:
        found = provision_declarations(p, by_file_short, include_theorems=True, by_short=by_short)
        for name in found: decl_to_provisions[name].append(p)
    for name, linked in decl_to_provisions.items():
        record = by_name.get(name)
        if not record:
            for p in linked: provision_rows.append({"book": p["stage8_book"], "canon": p["canon"], "clause": p["clause"], "stable_id": p.get("stable_id"), "version_track": p.get("version_track"), "declaration": name, "status": "no_elaborated_definition_export", **supplementary_link(p, name)})
            abstentions["no_elaborated_definition_export"] += 1
            continue
        try:
            mapping = Translator(record).translate()
        except Unsupported as exc:
            abstentions[str(exc)] += 1
            for p in linked: provision_rows.append({"book": p["stage8_book"], "canon": p["canon"], "clause": p["clause"], "stable_id": p.get("stable_id"), "version_track": p.get("version_track"), "declaration": name, "status": "abstained_unsupported", "reason": str(exc), **supplementary_link(p, name)})
            continue
        declaration = next((d for d in decls if d["name"] == name), {})
        mapping["source"]["extraction_normalization_policy"] = record.get("normalization_policy", [])
        actual_short = name.rsplit(".", 1)[-1]
        mapping["provision_refs"] = [{"book": p["stage8_book"], "canon": p["canon"], "clause": p["clause"],
            "stable_id": p.get("stable_id"), "version_track": p.get("version_track"),
            "claimed_declarations": [c for c in all_claimed_declarations(p)
                if c.rsplit(".", 1)[-1] == actual_short],
            "declared_module": p.get("lean_module"),
            "resolved_declaration": name,
            "resolved_declaration_file": declaration.get("file"),
            "link_resolution": "exact_module_and_declaration" if
                declaration.get("file") in {x.replace("\\", "/") for x in p.get("supporting_lean_modules", []) + p.get("mapping_modules", []) + ([p["lean_module"]] if p.get("lean_module") else [])}
                else "unique_global_declaration_name",
            "latin_text": p.get("latin_text"), "english_text": p.get("english_text"),
            "source_witness": p.get("source_witness") or p.get("source"),
            "alignment_status": p.get("alignment_status"),
            "mathematical_formalization": p.get("mathematical_formalization"),
            "legislative_applicability": p.get("legislative_applicability", "not_certified"),
            **supplementary_link(p, name),
            **(supplementary_source_reference(p["supplementary_authority_effect_id"])
               if supplementary_link(p, name) else {})} for p in linked]
        mapping["declaration_inventory"] = declaration
        proof = certificate_text(mapping)
        mapping["proof_correspondence"] = "certificate_generated_pending_compile" if proof else "no_renderable_correspondence_certificate"
        mapping["lean_certificate"] = proof
        if proof is None:
            abstentions["no_renderable_correspondence_certificate"] += 1
            for p in linked:
                provision_rows.append({"book": p["stage8_book"], "canon": p["canon"],
                    "clause": p["clause"], "stable_id": p.get("stable_id"), "version_track": p.get("version_track"),
                    "declaration": name, "status": "abstained_unsupported",
                    "reason": "no_renderable_correspondence_certificate", **supplementary_link(p, name)})
            continue
        mappings.append(mapping)
        status = "translated" if compile_solver else "not_solver_checked"
        if compile_solver:
            scenario = {"id": mapping["mapping_id"], "variables": mapping["solver_variables"], "evidence": [], "rules": []}
            try:
                checked = solve(scenario, mapping["formula"])
                formula_status = checked["query"]["satisfiable"]
                mapping["solver_check"] = {"status": formula_status, "base_status": checked["solver_status"], "query": checked.get("query"),
                    "epistemic_status": "abstract formula satisfiability only; free atoms are not evidence"}
                if formula_status == "sat": status = "compiled_and_sat_checked"
                elif formula_status == "unsat": status = "compiled_but_formula_unsat"
                else: status = "compiled_but_solver_unknown"
            except Exception as exc:
                mapping["solver_check"] = {"status": "abstained", "reason": str(exc)}
                status = "solver_compile_abstained"
        for p in linked:
            provision_rows.append({"book": p["stage8_book"], "canon": p["canon"], "clause": p["clause"],
                "stable_id": p.get("stable_id"), "version_track": p.get("version_track"),
                "declaration": name, "mapping_id": mapping["mapping_id"],
                "mapping_role": mapping["role"],
                "status": status, "logical_features": mapping["logical_features"],
                "proof_correspondence": mapping["proof_correspondence"],
                "legislative_applicability": p.get("legislative_applicability", "not_certified"),
                **supplementary_link(p, name)})
    def provision_key(p: dict) -> tuple:
        return (p.get("stage8_book", p.get("book")), p.get("stable_id") or
            (p.get("canon"), p.get("clause"), p.get("version_track")))
    represented = {provision_key(r) for r in provision_rows if not r.get("supplementary_authority_effect_id")}
    for p in candidates:
        if provision_key(p) not in represented:
            provision_rows.append({"book": p["stage8_book"], "canon": p.get("canon"),
                "clause": p.get("clause"), "stable_id": p.get("stable_id"), "version_track": p.get("version_track"),
                "status": "no_linked_declaration", "reason": "no_resolved_declared_rule_in_linked_module",
                "lean_module": p.get("lean_module"),
                "claimed_declarations": p.get("lean_declarations", [])})
    # Render certificates in one research-only file. Module imports are narrow
    # to the declaration set with generated correspondence claims.
    certs = [m for m in mappings if m.get("lean_certificate")]
    modules = sorted({m["declaration_inventory"]["file"] for m in certs})
    imports = "import CanonLaw.Stage4.CollegialVoting\n" + "\n".join("import " + x.removesuffix(".lean").replace("/", ".") for x in modules)
    cert_body = "\n\n".join(m["lean_certificate"] for m in certs)
    cert_path = HERE / "generated/LeanCorrespondenceCertificates.lean"
    cert_path.parent.mkdir(parents=True, exist_ok=True)
    cert_path.write_text(imports + "\n\n" + cert_body + "\n", encoding="utf-8")
    by_book = {}
    for book in range(1, 8):
        eligible = [p for p in candidates if p["stage8_book"] == book]
        provision_map_rows = [r for r in provision_rows if r["book"] == book]
        statutory_rows = [r for r in provision_map_rows if not r.get("supplementary_authority_effect_id")]
        book_mappings = [m for m in mappings if any(x["book"] == book for x in m["provision_refs"])]
        book_provision_key = lambda r: (r["book"], r.get("stable_id") or
            (r["canon"], r["clause"], r.get("version_track")))
        mapped_keys = {book_provision_key(r) for r in statutory_rows if r.get("mapping_id")}
        eligible_keys = {provision_key(p) for p in eligible}
        by_book[str(book)] = {"eligible_completed_provisions": len(eligible),
            "provisions_with_rule_mapping": len(mapped_keys),
            "unmapped_eligible_provisions": len(eligible_keys - mapped_keys),
            "unlinked_eligible_provisions": sum(r["status"] == "no_linked_declaration" for r in provision_map_rows),
            "provisions_with_definition_mapping": len({book_provision_key(r) for r in statutory_rows
                if r.get("mapping_id") and r.get("mapping_role") == "definition"}),
            "provisions_with_theorem_mapping": len({book_provision_key(r) for r in statutory_rows
                if r.get("mapping_id") and r.get("mapping_role") == "source_theorem_rule_schema"}),
            "provision_declaration_mappings": sum(1 for r in statutory_rows if r.get("mapping_id")),
            "supplementary_authority_declaration_mappings": sum(1 for r in provision_map_rows
                if r.get("mapping_id") and r.get("supplementary_authority_effect_id")),
            "solver_checked_provision_declaration_rows": sum(1 for r in statutory_rows if r["status"] == "compiled_and_sat_checked"),
            "supplementary_authority_solver_checked_rows": sum(1 for r in provision_map_rows
                if r["status"] == "compiled_and_sat_checked" and r.get("supplementary_authority_effect_id")),
            "proof_candidates": sum(1 for m in certs if any(x["book"] == book for x in m["provision_refs"])),
            "numeric_threshold_definition_mappings": sum("numeric_threshold" in m["logical_features"] for m in book_mappings)}
    result = {"method": "Lean-environment definition and theorem-type extraction plus strict structural templates",
        "definition_mappings": mappings, "provision_mappings": provision_rows,
        "coverage": {"extracted_prop_definitions": len(read_json(RESULTS / "lean-definitions.json")),
            "extracted_stage4_linked_theorems": len(stage4_theorem_records),
            "extracted_book7_theorem_types": len(book7_records),
            "mapped_definitions": sum(m.get("role") == "definition" for m in mappings),
            "mapped_theorem_rule_schemas": sum(m.get("role") == "source_theorem_rule_schema" for m in mappings),
            "mapped_stage4_theorem_schemas": sum(m.get("role") == "source_theorem_rule_schema" and
                any(x["book"] < 7 for x in m.get("provision_refs", [])) for m in mappings),
            "mapped_book7_theorems": sum(m.get("role") == "source_theorem_rule_schema" and
                any(x["book"] == 7 for x in m.get("provision_refs", [])) for m in mappings),
            "total_mapped_rules": len(mappings),
            "abstained_declarations": sum(abstentions.values()), "abstention_reasons": dict(abstentions),
            "rendered_lean_correspondence_certificates": len(certs), "certificate_file": str(cert_path.relative_to(ROOT)),
            "numeric_threshold_definition_mappings": sum("numeric_threshold" in m["logical_features"] for m in mappings),
            "eligible_completed_provisions": sum(v["eligible_completed_provisions"] for v in by_book.values()),
            "provisions_with_rule_mapping": sum(v["provisions_with_rule_mapping"] for v in by_book.values()),
            "supplementary_authority_declaration_mappings": sum(v["supplementary_authority_declaration_mappings"] for v in by_book.values()),
            "unmapped_eligible_provisions": sum(v["unmapped_eligible_provisions"] for v in by_book.values()),
            "unlinked_eligible_provisions": sum(v["unlinked_eligible_provisions"] for v in by_book.values()),
            "per_book": by_book,
            "solver_compiled_mappings": sum(1 for x in mappings if x.get("solver_check", {}).get("status") == "sat"),
            "mapping_semantics": "source-linked definitions and theorem rule schemas; never asserted as facts; opaque atoms stay unknown and every SAT model is an abstraction witness",
            "legislative_certification": "none"}}
    (RESULTS / "definition-mappings.json").write_text(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    (RESULTS / "mapping-coverage.json").write_text(json.dumps(result["coverage"], ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return result
