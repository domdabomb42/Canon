"""Small source-aligned rule AST; deterministic Lean emission for supported forms."""
from __future__ import annotations
import json
import re
import unicodedata

SCHEMA={"type":"object","additionalProperties":False,
 "required":["supported","predicates","rules","blockers"],
 "properties":{
  "supported":{"type":"boolean"},
  "predicates":{"type":"array","items":{"type":"object","additionalProperties":False,
    "required":["name","source_quote","meaning"],"properties":{
      "name":{"type":"string"},"source_quote":{"type":"string"},"meaning":{"type":"string"}}}},
  "rules":{"type":"array","items":{"type":"object","additionalProperties":False,
    "required":["name","premises","conclusion","source_quote","direction"],"properties":{
      "name":{"type":"string"},"premises":{"type":"array","items":{"type":"string"}},
      "conclusion":{"type":"string"},"source_quote":{"type":"string"},
      "direction":{"type":"string","enum":["sufficient","necessary"]}}}},
  "blockers":{"type":"array","items":{"type":"string"}}}}
IDENT=re.compile(r"^[a-z][A-Za-z0-9_]*$")


def normalize_identifiers(model):
    """Change labels into Lean identifiers without changing rule relationships."""
    if not model.get("supported"):
        return model
    def slug(value,prefix):
        ascii_text=unicodedata.normalize("NFKD",value).encode("ascii","ignore").decode("ascii")
        text=re.sub(r"[^A-Za-z0-9]+","_",ascii_text).strip("_").lower()
        if not text:raise ValueError("Empty identifier after normalization")
        return prefix+text
    mapping={p["name"]:slug(p["name"],"p_") for p in model["predicates"]}
    if len(mapping)!=len(model["predicates"]) or len(set(mapping.values()))!=len(mapping):
        raise ValueError("Predicate names collide after normalization")
    normalized={**model,"predicates":[{**p,"name":mapping[p["name"]]} for p in model["predicates"]],
                "rules":[{**r,"name":slug(r["name"],"r_"),
                          "premises":[mapping[x] for x in r["premises"]],
                          "conclusion":mapping[r["conclusion"]]} for r in model["rules"]]}
    return normalized


def prompt(source, ir):
    return ("Extract a conservative unary relation model from this exact Latin canon clause. "
            "Return only JSON matching the schema. A predicate is a named Person→Prop input; "
            "it does not assert any fact. Each predicate and rule must have an exact contiguous "
            "Latin source_quote. In a rule, premises and conclusion refer to predicate names. "
            "Use direction=sufficient only if the text supports premises implying conclusion; "
            "direction=necessary only if the text makes the listed premises necessary for the conclusion. "
            "An ordinary Latin 'si A, B' supports A → B; it does not establish B → A. "
            "A named predicate may represent the local source claim that a person needs an item, "
            "without asserting that claim globally or deciding validity. "
            "Do not turn 'only if' into 'if'. Do not interpret lack of evidence as false. "
            "Do not encode complex rights, duties, permissions, penal effects, sacramental validity, "
            "or complex exceptions with this small unary language. If the clause cannot be "
            "represented without losing material qualifiers, supported=false, empty predicates/rules, "
            "and explain blockers. A partial model is unsupported unless the omitted scope is "
            "clearly identified as a blocker. The source proposition will remain review pending.\n"
            +json.dumps({"source":source,"extraction":{k:v for k,v in ir.items() if k!="template"}},ensure_ascii=False))


def validate(model,source):
    if not isinstance(model,dict) or set(model)!={"supported","predicates","rules","blockers"}:
        raise ValueError("Rule AST fields invalid")
    if not isinstance(model["supported"],bool) or not all(isinstance(model[k],list) for k in ("predicates","rules","blockers")):
        raise ValueError("Rule AST types invalid")
    if not all(isinstance(x,str) for x in model["blockers"]):raise ValueError("Blockers invalid")
    if not model["supported"]:
        if model["predicates"] or model["rules"] or not model["blockers"]:
            raise ValueError("Unsupported AST needs blockers and no rules")
        return model
    latin=source["latin_text"]
    names=set()
    for p in model["predicates"]:
        if not isinstance(p,dict) or set(p)!={"name","source_quote","meaning"} or not IDENT.fullmatch(p["name"]):
            raise ValueError("Predicate invalid")
        if p["name"] in names or not p["source_quote"] or p["source_quote"] not in latin or not isinstance(p["meaning"],str):
            raise ValueError("Predicate source alignment invalid")
        names.add(p["name"])
    if len(names)<2 or not model["rules"]:raise ValueError("AST needs at least two predicates and a rule")
    rule_names=set()
    for rule in model["rules"]:
        if not isinstance(rule,dict) or set(rule)!={"name","premises","conclusion","source_quote","direction"}:
            raise ValueError("Rule fields invalid")
        if not IDENT.fullmatch(rule["name"]) or rule["name"] in rule_names:
            raise ValueError("Rule name invalid")
        rule_names.add(rule["name"])
        if not isinstance(rule["premises"],list) or not rule["premises"] or not all(isinstance(x,str) and x in names for x in rule["premises"]):
            raise ValueError("Rule premises invalid")
        if rule["conclusion"] not in names or rule["conclusion"] in rule["premises"]:
            raise ValueError("Rule conclusion invalid")
        if rule["direction"] not in {"sufficient","necessary"} or not rule["source_quote"] or rule["source_quote"] not in latin:
            raise ValueError("Rule direction or quote invalid")
        if rule["direction"]=="necessary" and re.search(r"\bsi\b",rule["source_quote"],re.I):
            raise ValueError("An ordinary Latin si clause cannot be reversed into a necessary condition")
    return model


def generate(source,model):
    validate(model,source)
    if not model["supported"]:raise ValueError("Unsupported AST has no Lean code")
    prefix=f"Canon{source['canon']}_{re.sub(r'[^A-Za-z0-9_]','_',source['clause'])}_"
    lines=["import Std","set_option autoImplicit false","namespace CanonLaw.LocalQwen","",
           f"/- Latin witness SHA-256: {source['witness_sha256']}. Review pending. -/",
           f"structure {prefix}Facts (Person : Type) where"]
    for p in model["predicates"]:
        lines.append(f"  /- {p['source_quote'].replace('-/', '- / ')} -/")
        lines.append(f"  {p['name']} : Person → Prop")
    lines.append("")
    for rule in model["rules"]:
        lines.append(f"/- {rule['source_quote'].replace('-/', '- / ')}; {rule['direction']} route. -/")
        premise=" ∧ ".join(f"f.{name} p" for name in rule["premises"])
        conclusion=f"f.{rule['conclusion']} p"
        antecedent,consequent=(premise,conclusion) if rule["direction"]=="sufficient" else (conclusion,premise)
        lines.append(f"def {prefix}{rule['name']} (Person : Type) (f : {prefix}Facts Person) : Prop :=")
        lines.append(f"  ∀ p : Person, ({antecedent}) → ({consequent})")
        lines.append("")
    lines.append("end CanonLaw.LocalQwen")
    return "\n".join(lines)+"\n"
