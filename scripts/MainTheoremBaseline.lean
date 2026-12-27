/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.OriginalCalibratedWeakExistence

open Lean Elab Command

private def roots : List Name :=
  [`LSV.OriginalLSVCoefficientValues.original_calibrated_weak_existence,
   `LSV.OriginalLSVCoefficientValues.original_calibrated_weak_existence_point]

-- Record reduction data as well as types. Theorem proofs have a separate axiom audit.
private def declarationData (info : ConstantInfo) : String × List Expr × List Name :=
  match info with
  | .axiomInfo _ => ("axiom", [], [])
  | .thmInfo _ => ("theorem", [], [])
  | .defnInfo d => ("definition", [d.value], [])
  | .opaqueInfo d => ("opaque", [d.value], [])
  | .quotInfo _ => ("quotient", [], [])
  | .inductInfo d =>
      (s!"inductive:{d.numParams}:{d.numIndices}:{d.numNested}:{d.ctors}", [], d.all ++ d.ctors)
  | .ctorInfo d =>
      (s!"constructor:{d.cidx}:{d.numParams}:{d.numFields}", [], [d.induct])
  | .recInfo d =>
      let rules := d.rules.map fun rule => (rule.ctor, rule.nfields)
      (s!"recursor:{d.numParams}:{d.numIndices}:{d.numMotives}:{d.numMinors}:{d.k}:{rules}",
        d.rules.map (·.rhs), d.all ++ d.rules.map (·.ctor))

private def statementClosure (env : Environment) : CoreM (Array (Name × String)) := do
  let mut pending := roots.toArray
  let mut seen : NameSet := {}
  let mut rows := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then
      continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Missing referenced declaration {name}"
    let (kind, values, related) := declarationData info
    let expressions := info.type :: values
    let fingerprints := expressions.map (·.hash)
    rows := rows.push (name, s!"{name}\t{kind}\t{info.levelParams}\t{fingerprints}")
    pending := pending ++ related.toArray
    for expression in expressions do
      pending := pending ++ expression.getUsedConstantsAsSet.toList.toArray
  return rows.qsort fun left right => Name.quickLt left.1 right.1

set_option maxHeartbeats 0 in
run_cmd do
  let rows ← liftCoreM <| statementClosure (← getEnv)
  let localFile := "verification/local/main-theorem-baseline.tsv"
  IO.FS.createDirAll "verification/local"
  IO.FS.writeFile localFile <| String.intercalate "\n" (rows.toList.map Prod.snd) ++ "\n"
  logInfo m!"Recorded {rows.size} declarations in {localFile}"
