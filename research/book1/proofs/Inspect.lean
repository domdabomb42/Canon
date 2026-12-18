import CanonLaw
import Lean
import Lean.Util.FoldConsts

open Lean Elab Command

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def parseDeclarationName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n part => Name.str n part) Name.anonymous

private def resultType : Expr → Expr
  | .forallE _ _ body _ => resultType body
  | e => e

/- Exact kernel constant dependencies. This reads only compiled declarations
and writes a research artifact; it does not add production declarations. -/
run_cmd do
  let env ← getEnv
  let raw ← IO.FS.readFile "research/book1/results/declaration-names.txt"
  let mut rows : Array Json := #[]
  for rawName in raw.splitOn "\n" do
    let s := rawName.trimAscii.toString
    if s.isEmpty then continue
    let name := parseDeclarationName s
    match env.find? name with
    | none =>
        rows := rows.push (Json.mkObj [
          ("name", toJson s), ("found", toJson false)])
    | some info =>
        let proposition ← liftTermElabM do Lean.Meta.isProp info.type
        let returnsPropSort := match resultType info.type with
          | .sort .zero => true
          | _ => false
        let typeRefs := info.type.getUsedConstants.map Name.toString
        let value := info.value? (allowOpaque := true)
        let valueRefs := match value with
          | some expr => expr.getUsedConstants.map Name.toString
          | none => #[]
        rows := rows.push (Json.mkObj [
          ("name", toJson s),
          ("found", toJson true),
          ("proposition", toJson proposition),
          ("returns_prop_sort", toJson returnsPropSort),
          ("type_dependencies", toJson typeRefs),
          ("value_dependencies", toJson valueRefs),
          ("value_available", toJson value.isSome)])
  IO.FS.writeFile "research/book1/results/lean-dependencies.json"
    (Json.arr rows).compress
  logInfo m!"Book I research inspected {rows.size} names."
