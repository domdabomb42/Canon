import CanonLaw
import Lean
import Lean.Util.FoldConsts

open Lean Elab Command

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def parseDeclarationName (s : String) : Name :=
  (s.splitOn ".").foldl
    (fun n part => Name.str n part)
    Name.anonymous

run_cmd do
  let env ← getEnv
  let raw ← IO.FS.readFile
    "review/stage2/declaration-names.txt"

  let mut rows : Array Json := #[]

  for s in raw.splitOn "\n" do
    if s.isEmpty then
      continue

    let name := parseDeclarationName s

    match env.find? name with
    | none =>
        throwError m!"Missing declaration: {name}"

    | some info =>
        let typeRefs :=
          info.type.getUsedConstants.map
            (fun (n : Lean.Name) => Lean.Name.toString n)

        let value := info.value? (allowOpaque := true)

        let valueRefs :=
          match value with
          | some expr =>
              expr.getUsedConstants.map
                (fun (n : Lean.Name) => Lean.Name.toString n)
          | none => #[]

        rows := rows.push (Json.mkObj [
          ("name", toJson s),
          ("type_dependencies", toJson typeRefs),
          ("value_dependencies", toJson valueRefs),
          ("value_available", toJson value.isSome)
        ])

  IO.FS.writeFile
    "review/stage2/lean-constant-dependencies.json"
    (Json.arr rows).compress

  logInfo m!"Inspected {rows.size} declarations."
