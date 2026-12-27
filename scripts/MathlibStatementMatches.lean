/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import VerificationImports

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let constants := env.constants.toList
  let mut mathlib : Std.HashMap UInt64 (Array (Name × ConstantInfo)) := {}
  let mut project := #[]
  for (name, info) in constants do
    unless info.isTheorem && privateToUserName name == name && !name.isInternalDetail do
      continue
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.allImportedModuleNames[index.toNat]!
    match moduleName.getRoot with
    | `Mathlib => mathlib := mathlib.insert info.type.hash ((mathlib.getD info.type.hash #[]).push (name, info))
    | `LSV | `Foundations | `FixedPointTheorems => project := project.push (name, info)
    | _ => pure ()
  let mut rows := #[]
  for (name, info) in project do
    for (candidate, mathlibInfo) in mathlib.getD info.type.hash #[] do
      if info.levelParams == mathlibInfo.levelParams && info.type.eqv mathlibInfo.type then
        rows := rows.push s!"{name}\t{candidate}"
  rows := rows.qsort (· < ·)
  IO.FS.createDirAll "verification/local"
  IO.FS.writeFile "verification/local/mathlib-statement-matches.tsv" <|
    "declaration\tmathlib_declaration\n" ++ String.join (rows.toList.map (· ++ "\n"))
  logInfo m!"Found {rows.size} structural matches for {project.size} public project theorems"
