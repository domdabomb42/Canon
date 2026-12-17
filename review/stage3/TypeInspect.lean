import CanonLaw
import Lean
import Lean.Structure
import Lean.Util.FoldConsts

open Lean Elab Command

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def resultType : Expr → Expr
  | .forallE _ _ body _ => resultType body
  | e => e

private def resultKind (e : Expr) : String :=
  match resultType e with
  | .sort .zero => "Prop"
  | .sort _ => "Type_or_Sort"
  | .const n _ =>
      if n == ``Bool then "Bool"
      else "other"
  | _ => "other"

private def declarationKind
    (env : Environment)
    (info : ConstantInfo) : String :=
  match info with
  | .inductInfo _ =>
      if (getStructureInfo? env info.name).isSome then
        "structure"
      else
        "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .defnInfo v =>
      match v.hints with
      | .abbrev => "abbrev"
      | _ => "definition"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | _ => "other"

run_cmd do
  let env ← getEnv

  let names := env.constants.fold
    (init := (#[] : Array Name))
    (fun acc (name : Name) _ =>
      if (Name.toString name).startsWith "CanonLaw." then
        acc.push name
      else
        acc)

  let rows ← liftTermElabM do
    let mut rows : Array Json := #[]

    for name in names do
      match env.find? name with
      | none => pure ()
      | some info =>
          let kind := declarationKind env info
          let result := resultKind info.type
          let signature ← Meta.ppExpr info.type

          let fields : Array String :=
            match getStructureInfo? env name with
            | some s =>
                s.fieldNames.map
                  (fun (n : Name) => Name.toString n)
            | none => #[]

          let constructors : List String :=
            match info with
            | .inductInfo v =>
                v.ctors.map
                  (fun (n : Name) => Name.toString n)
            | _ => []

          let dependencies :=
            info.type.getUsedConstants.map
              (fun (n : Name) => Name.toString n)

          rows := rows.push (Json.mkObj [
            ("name", toJson (Name.toString name)),
            ("kind", toJson kind),
            ("result_kind", toJson result),
            ("signature", toJson signature.pretty),
            ("structure_fields", toJson fields),
            ("constructors", toJson constructors),
            ("type_dependencies", toJson dependencies)
          ])

    pure rows

  IO.FS.writeFile
    "review/stage3/lean-environment-types.json"
    (Json.arr rows).compress

  logInfo m!"Inspected {rows.size} project constants."
