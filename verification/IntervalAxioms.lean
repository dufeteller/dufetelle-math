/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.GeneralTheorem

open Lean Elab Command

/-! Audit all declarations in the open interval modules, including helpers. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modCount : Nat := 0
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let modules := env.allImportedModuleNames
  for h : i in [:modules.size] do
    if (`LSV.Interval).isPrefixOf modules[i] then
      modCount := modCount + 1
      let md := env.header.moduleData[i]!
      for info in md.constants do
        let name := info.name
        count := count + 1
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {name}"
        if let .thmInfo _ := info then
          thms := thms + 1
        for dependency in ← collectAxioms name do
          unless allowed.contains dependency do
            throwError "{name} uses an unexpected axiom {dependency}"
  if count == 0 || thms == 0 then
    throwError "No interval proofs were loaded"
  logInfo m!"Audited {count} interval declarations, including {thms} theorem declarations in {modCount} modules"

-- Check both the client interface and the concrete stochastic and analytic outputs.
open LSV.Interval MeasureTheory

example {d : Model} {P : Potential d} {D : Directions d}
    (A : Target d) (B : Bounds P D) (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    Nonempty (CalibratedSolution A B μ) :=
  calibrated_weak_existence A B μ hμ

example {d : Model} {P : Potential d} {D : Directions d} {A : Target d} {B : Bounds P D}
    {μ : ProbabilityMeasure (ℝ × ℝ)} (S : CalibratedSolution A B μ)
    {β : ℝ} (hb : B.betaMax = ↑β) (δ r : ℝ) (hδ : 0 < δ)
    (hr : 1 < r ∧ r < 2 * β / (1 + β)) :
    ExactMoment d S.p S.law ∧ Sobolev d (d.extended S.p) δ r :=
  ⟨S.exact,S.regularity δ hδ r ((B.allows_finite hb).mpr hr)⟩

#check LSV.Interval.Bounds.allows_finite
#print axioms LSV.Interval.Bounds.allows_finite
#check LSV.Interval.Bounds.allows_infinite
#print axioms LSV.Interval.Bounds.allows_infinite
#check LSV.Interval.calibrated_interior_existence
#print axioms LSV.Interval.calibrated_interior_existence
#check LSV.Interval.calibrated_sobolev_existence
#print axioms LSV.Interval.calibrated_sobolev_existence
#check LSV.Interval.calibrated_planar_existence
#print axioms LSV.Interval.calibrated_planar_existence
#check LSV.Interval.InteriorEquation.superposition
#print axioms LSV.Interval.InteriorEquation.superposition
#check LSV.Interval.InteriorEquation.PathLaw.nonexit
#print axioms LSV.Interval.InteriorEquation.PathLaw.nonexit
#check LSV.Interval.InteriorEquation.PathLaw.sde
#print axioms LSV.Interval.InteriorEquation.PathLaw.sde
#check LSV.Interval.InteriorEquation.PathLaw.exact_moment
#print axioms LSV.Interval.InteriorEquation.PathLaw.exact_moment
#check LSV.Interval.InteriorEquation.PathLaw.true_price
#print axioms LSV.Interval.InteriorEquation.PathLaw.true_price
#check LSV.Interval.CalibratedSolution.density_integrable
#print axioms LSV.Interval.CalibratedSolution.density_integrable
#check LSV.Interval.CalibratedSolution.raw_derivatives
#print axioms LSV.Interval.CalibratedSolution.raw_derivatives
#check LSV.Interval.calibrated_weak_existence
#print axioms LSV.Interval.calibrated_weak_existence
