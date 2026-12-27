/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.FluxEstimates

open Lean Elab Command

/-! Audit all declarations in the flux-estimate modules, including helpers. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      if (`LSV.Calibration.FluxEstimates).isPrefixOf env.allImportedModuleNames[index.toNat]! then
        count := count + 1
        for dependency in ← collectAxioms name do
          unless allowed.contains dependency do
            logError m!"{name} uses an unexpected axiom: {dependency}"
  if count == 0 then
    throwError "No flux-estimate declarations were loaded"
  logInfo m!"Audited the transitive axioms of {count} flux-estimate declarations"
