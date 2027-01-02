/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.Recalibration

/-! Check the publication manifest against the public environment of this import alone. -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let lines ← IO.FS.lines "docs/RECALIBRATION_RESULTS.tsv"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut ids : Std.HashSet String := {}
  let mut modules : Std.HashSet String := {}
  let mut defs := 0
  for line in lines.toList.drop 1 do
    let [key, kind, _, name, owner, _] := line.splitOn "\t"
      | throwError "Malformed recalibration manifest row {line}"
    let n := name.toName
    if seen.contains n || ids.contains key then throwError "Duplicate recalibration entry {key} or {name}"
    seen := seen.insert n
    ids := ids.insert key
    modules := modules.insert owner
    let some idx := env.getModuleIdxFor? n | throwError "Missing recalibration declaration {name}"
    unless env.allImportedModuleNames[idx.toNat]!.toString == owner do
      throwError "Incorrect recalibration import {owner} for {name}"
    let some info := env.find? n | throwError "Inaccessible recalibration declaration {name}"
    if privateToUserName n != n || n.isInternalDetail then throwError "Nonpublic entry {name}"
    match info, kind with
    | .thmInfo _, "theorem" => pure ()
    | .defnInfo _, "definition" => defs := defs + 1
    | _, _ => throwError "Incorrect recalibration kind {kind} for {name}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "Unexpected axioms for {name}: {axioms}"
  unless seen.size == 580 && modules.size == 527 && defs == 8 do
    throwError "Unexpected recalibration selection size, module count or number of definitions"
  logInfo m!"recalibration: {seen.size - defs} theorems and {defs} definitions in {modules.size} modules."
