"""Qwen-authored, clause-specific Lean candidates with conservative gates."""
from __future__ import annotations
import re
from pathlib import Path

CODE_SCHEMA = {"type":"object","additionalProperties":False,
    "required":["supported","source_quote","lean_code","declarations","blockers"],
    "properties":{
        "supported":{"type":"boolean"},
        "source_quote":{"type":"string"},
        "lean_code":{"type":"string"},
        "declarations":{"type":"array","items":{"type":"object","additionalProperties":False,
            "required":["name","source_quote","role"],
            "properties":{"name":{"type":"string"},"source_quote":{"type":"string"},
                          "role":{"type":"string","enum":["definition","assumption","theorem"]}}}},
        "blockers":{"type":"array","items":{"type":"string"}}}}

DECL = re.compile(r"(?m)^\s*(?:def|theorem|lemma|inductive|structure|abbrev)\s+([A-Za-z][A-Za-z0-9_']*)\b")
DISALLOWED = re.compile(r"\b(?:axiom|constant|opaque|sorry|admit|unsafe|partial)\b")
GENERIC = re.compile(r"\(\s*premise\s+consequence\s*:\s*Prop\s*\)")
TAUTOLOGY = re.compile(r":=\s*(?:true|True)\b")
EXECUTION = re.compile(r"#eval|#reduce|\brun_tac\b|\brun_cmd\b|\binitialize\b|\belab\b|\bmacro\b|\bsyntax\b|\bIO\b|\bnative_decide\b|\bopen\s+System\b")


def safe_for_lean(code):
    """Narrow source gate before any model-authored Lean reaches the compiler."""
    if not isinstance(code,str) or len(code)>20000:
        raise ValueError("Lean source is missing or too large")
    imports=re.findall(r"(?m)^\s*import\s+(.+)$",code)
    if imports != ["Std"]:
        raise ValueError("Only a single import Std is allowed in model-authored code")
    if DISALLOWED.search(code) or EXECUTION.search(code) or GENERIC.search(code) or TAUTOLOGY.search(code):
        raise ValueError("Lean source contains a forbidden execution, proof gap, or generic placeholder")
    return code


def candidate_prompt(source, ir):
    import json
    return ("Write a clause-specific Lean 4 candidate for the exact Latin witness and extracted roles below. "
            "Return only JSON matching the schema. If the legal structure cannot be represented faithfully, "
            "set supported=false, lean_code='', declarations=[], and explain blockers. "
            "A source-scoped rule can be defined as a Prop over explicitly supplied relations; "
            "defining that rule does not assert it true or create a Lean axiom. "
            "Do not try to prove the canon's normative or theological assertion from first principles. "
            "Define the source proposition and prove only consequences conditional on that proposition. "
            "Terms whose factual criteria are absent may be named predicate inputs; do not infer their truth. "
            "Missing factual criteria alone are not a reason to return unsupported. "
            "A candidate containing only clause-specific definitions is valid; no theorem is required. "
            "Do not add an existence theorem or a theorem with a missing proof. "
            "The extraction's template label is provisional and must not itself be a blocker. "
            "A supported candidate must contain a complete Lean module starting with 'import Std', "
            "then 'set_option autoImplicit false', then namespace CanonLaw.LocalQwen. "
            "Use source-specific declaration names beginning Canon{number}_{clause}_. "
            "Define named predicates or relations for the actual provision. Do not use a generic "
            "(premise consequence : Prop) interface. Distinguish premises, effects, exceptions, "
            "authority, and necessary versus sufficient conditions. Never infer permission from silence. "
            "Facts and rule applicability must remain explicit inputs. Do not invent factual defaults. "
            "Prove only consequences justified by definitions and explicitly supplied facts. "
            "No axiom, constant, opaque, sorry, admit, unsafe or partial. "
            "For each declaration provide its exact name, an exact Latin substring supporting it, "
            "and role: definition, assumption, or theorem. If no substantive named definition can be made, "
            "return unsupported. English is unreviewed context, not a certified translation. "
            "Example shape for a DIFFERENT hypothetical rule: def Canon900_main_Eligibility "
            "(Person : Type) (registered eligible : Person → Prop) : Prop := "
            "∀ p, registered p → eligible p. A theorem may apply that named rule "
            "only when the rule and registration are explicit hypotheses. "
            "The result is a candidate for qualified canonical review, not law-in-force certification.\n"
            .replace("{number}",str(source["canon"]))
            .replace("{clause}",re.sub(r"[^A-Za-z0-9_]","_",source["clause"]))
            + json.dumps({"source":source,"extraction":{k:v for k,v in ir.items() if k!="template"}},ensure_ascii=False))


def validate_candidate(candidate, source):
    if not isinstance(candidate,dict) or set(candidate) != set(CODE_SCHEMA["required"]):
        raise ValueError("Candidate JSON has missing or extra fields")
    if not isinstance(candidate["supported"],bool) or not all(isinstance(candidate[k],str) for k in ("source_quote","lean_code")):
        raise ValueError("Candidate scalar fields are invalid")
    if not isinstance(candidate["declarations"],list) or not isinstance(candidate["blockers"],list) or not all(isinstance(x,str) for x in candidate["blockers"]):
        raise ValueError("Candidate arrays are invalid")
    latin=source["latin_text"]
    if not candidate["supported"]:
        if candidate["lean_code"] or candidate["declarations"] or not candidate["blockers"]:
            raise ValueError("Unsupported candidate must contain blockers and no Lean code")
        if candidate["source_quote"] and candidate["source_quote"] not in latin:
            raise ValueError("Unsupported candidate source quote is not exact Latin")
        return candidate
    if not candidate["source_quote"] or candidate["source_quote"] not in latin:
        raise ValueError("Candidate source quote is not exact Latin")
    code=candidate["lean_code"]
    prefix=f"Canon{source['canon']}_{re.sub(r'[^A-Za-z0-9_]','_',source['clause'])}_"
    if not code.startswith("import Std\n") or "set_option autoImplicit false" not in code or "namespace CanonLaw.LocalQwen" not in code or "end CanonLaw.LocalQwen" not in code:
        raise ValueError("Candidate lacks the required explicit Lean module frame")
    safe_for_lean(code)
    names=DECL.findall(code)
    if not names or not all(name.startswith(prefix) for name in names):
        raise ValueError("Every Lean declaration must have a clause-specific name")
    mapped=[]
    for row in candidate["declarations"]:
        if not isinstance(row,dict) or set(row)!={"name","source_quote","role"}:
            raise ValueError("Invalid declaration mapping")
        if row["name"] not in names or row["role"] not in {"definition","assumption","theorem"} or not row["source_quote"] or row["source_quote"] not in latin:
            raise ValueError("Declaration lacks exact source alignment")
        mapped.append(row["name"])
    if set(mapped)!=set(names) or len(mapped)!=len(names):
        raise ValueError("Every Lean declaration needs one source mapping")
    if not any(re.search(r"\b(?:def|inductive|structure)\s+"+re.escape(name)+r"\b",code) for name in names):
        raise ValueError("Candidate has no substantive named definition")
    return candidate
