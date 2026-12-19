import Lean
import CanonLaw.Stage4.PeopleOfGod
import CanonLaw.Stage4.CollegialVoting
import CanonLaw.Stage4.TemporalGoods

open Lean Elab Command

partial def exprJson : Expr → Json
  | .bvar i => Json.mkObj [("tag", "bvar"), ("index", toJson i)]
  | .fvar id => Json.mkObj [("tag", "fvar"), ("id", toJson id.name.toString)]
  | .mvar id => Json.mkObj [("tag", "mvar"), ("id", toJson id.name.toString)]
  | .sort u => Json.mkObj [("tag", "sort"), ("level", toJson (toString u))]
  | .const n ls => Json.mkObj [("tag", "const"), ("name", toJson n.toString),
      ("levels", toJson (ls.map toString))]
  | e@(.app _ _) =>
      Json.mkObj [("tag", "app"), ("fn", exprJson e.getAppFn),
        ("args", Json.arr (e.getAppArgs.map exprJson))]
  | .lam n t b _ => Json.mkObj [("tag", "lam"), ("name", toJson n.toString),
      ("type", exprJson t), ("body", exprJson b)]
  | .forallE n t b _ => Json.mkObj [("tag", "forall"), ("name", toJson n.toString),
      ("type", exprJson t), ("body", exprJson b)]
  | .letE n t v b _ => Json.mkObj [("tag", "let"), ("name", toJson n.toString),
      ("type", exprJson t), ("value", exprJson v), ("body", exprJson b)]
  | .lit (.natVal n) => Json.mkObj [("tag", "nat"), ("value", toJson n)]
  | .lit (.strVal s) => Json.mkObj [("tag", "str"), ("value", toJson s)]
  | .mdata _ b => exprJson b
  | .proj n i b => Json.mkObj [("tag", "proj"), ("type", toJson n.toString),
      ("index", toJson i), ("struct", exprJson b)]

run_cmd do
  let env ← getEnv
  for n in [
    `CanonLaw.Stage4.PeopleOfGod.FaithfulMissionByCanon204,
    `CanonLaw.Stage4.CollegialVoting.HasAbsoluteMajority,
    `CanonLaw.Stage4.TemporalGoods.RequiresCanon1291Authorization
  ] do
    match env.find? n with
    | none => logInfo m!"{n}: missing"
    | some ci =>
      let value := ci.value?.getD ci.type
      let typeText ← liftTermElabM do
        return toString (← Lean.Meta.ppExpr ci.type)
      let valueText ← liftTermElabM do
        return toString (← Lean.Meta.ppExpr value)
      let row := Json.mkObj [("name", toJson n.toString), ("type", exprJson ci.type),
        ("value", exprJson value), ("type_text", toJson typeText),
        ("value_text", toJson valueText)]
      liftIO <| IO.FS.writeFile s!"research/stage8/results/{n}.json" row.compress
