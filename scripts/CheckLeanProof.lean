/-! Append to a proof submission to audit declarations introduced by it. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let fresh := env.checked.get.constants.foldStage2
    (fun entries name info => entries.push (name, info)) #[]
  for (name, info) in fresh do
    if let .axiomInfo _ := info then
      throwError "New axiom: {name}"
    let used ← collectAxioms name
    unless used.all allowed.contains do
      throwError "{name} uses forbidden axioms: {used.filter (!allowed.contains ·)}"
  logInfo m!"Proof audit completed for {fresh.size} declarations."
