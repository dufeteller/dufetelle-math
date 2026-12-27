/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import VerificationImports

open Lean Elab Command

private def csvCell (cell : String) : String :=
  "\"" ++ cell.replace "\"" "\"\"" ++ "\""

private def csvRow (cells : List String) : String :=
  String.intercalate "," (cells.map csvCell) ++ "\n"

private def moduleFor (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some idx => env.allImportedModuleNames[idx.toNat]!
  | none => .anonymous

private def moduleText (name : Name) : String :=
  if name == .anonymous then "<unknown-module>" else name.toString

private def constantKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def writeEdges (handle : IO.FS.Handle) (env : Environment)
    (name origin kind : String) (expression : Expr) : IO Nat := do
  let dependencies := expression.getUsedConstants.qsort Name.quickLt
  let rows := dependencies.toList.map fun dependency =>
    csvRow [name, origin, kind, dependency.toString, moduleText (moduleFor env dependency)]
  handle.putStr (String.join rows)
  return dependencies.size

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let declarations := env.constants.toList.filterMap fun (name, info) =>
    let origin := moduleFor env name
    if (`LSV).isPrefixOf origin || (`Foundations).isPrefixOf origin ||
        (`FixedPointTheorems).isPrefixOf origin || (`DufetelleMath).isPrefixOf origin then
      some (name, origin, info)
    else none
  let declarations := declarations.mergeSort (fun left right => Name.quickLt left.1 right.1)
  IO.FS.createDirAll "verification/local"
  let edges ← IO.FS.Handle.mk "verification/local/declaration-dependencies.csv" .write
  let nodes ← IO.FS.Handle.mk "verification/local/declaration-nodes.csv" .write
  edges.putStr <| csvRow ["declaration", "module", "dependency_kind", "dependency", "dependency_module"]
  nodes.putStr <| csvRow ["declaration", "user_name", "module", "visibility", "kind", "value_available"]
  let mut count := 0
  for (name, origin, info) in declarations do
    let userName := privateToUserName name
    let visibility :=
      if userName != name then "private"
      else if name.isInternalDetail then "internal"
      else "public"
    let value := info.value? (allowOpaque := true)
    let nameText := name.toString
    let originText := origin.toString
    nodes.putStr <| csvRow [nameText, userName.toString, originText, visibility,
      constantKind info, toString value.isSome]
    count := count + (← writeEdges edges env nameText originText "type" info.type)
    if let some expression := value then
      count := count + (← writeEdges edges env nameText originText "value" expression)
  edges.flush
  nodes.flush
  logInfo m!"Wrote {declarations.length} declarations and {count} dependency edges to verification/local/declaration-dependencies.csv"
