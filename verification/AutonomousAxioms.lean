/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Autonomous
import LSV.Direct

/-! Check the selected-law proof, all new modules and their transitive axioms. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let modules := env.allImportedModuleNames
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut modCount : Nat := 0
  for h : i in [:modules.size] do
    if (`LSV.Autonomous).isPrefixOf modules[i] then
      modCount := modCount + 1
      for info in env.header.moduleData[i]!.constants do
        count := count + 1
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom {info.name}"
        if let .thmInfo _ := info then
          thms := thms + 1
        for dependency in ← collectAxioms info.name do
          unless allowed.contains dependency do
            throwError "{info.name} uses an unexpected axiom {dependency}"
  if thms == 0 then throwError "No autonomous-factor proofs loaded"
  logInfo m!"Audited {count} declarations including {thms} theorems in {modCount} autonomous-factor modules"
  let root := `LSV.Interval.calibrated_strong_existence
  let mut seen : NameSet := {}
  let mut pending := #[root]
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | continue
    let mod := modules[idx.toNat]!
    unless (`LSV).isPrefixOf mod || (`Foundations).isPrefixOf mod ||
        (`DufetelleMath).isPrefixOf mod || (`FixedPointTheorems).isPrefixOf mod do
      continue
    let some info := env.find? name | throwError "Missing declaration {name}"
    pending := pending ++ info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstants
  for name in [`LSV.Interval.calibrated_weak_existence,
      `LSV.Interval.Direct.calibrated_weak_existence] do
    unless env.contains name do throwError "Historical result missing {name}"
    if seen.contains name then throwError "Unexpected high-level shortcut through {name}"
  for name in [`LSV.Interval.calibrated_weak_existence_log,
      `LSV.Interval.Family.log_section, `LSV.Interval.Bounds.log_powers,
      `LSV.Interval.PlaneSequence.strip_budget, `LSV.Interval.PlaneSequence.lm_limit,
      `LSV.Interval.PlaneSequence.log_regular, `LSV.Interval.Selected.bracket,
      `LSV.Interval.Selected.occupation_test, `LSV.Interval.Selected.path_budget,
      `LSV.Interval.CalibratedSolution.price_first, `LSV.Interval.Selected.same_law_unique,
      `LSV.Interval.Source.diagonal, `LSV.Interval.SolutionMap.realizes,
      `LSV.Interval.CashEquation.true_price, `LSV.Interval.CalibratedSolution.exact_on] do
    unless seen.contains name do throwError "Missing proof dependency {name}"
    logInfo m!"Verified proof dependency {name}"

open LSV.Interval MeasureTheory

example {d : Model} {P : Potential d} {D : Directions d} (A : Target d)
    (B : Bounds P D) (μ : ProbabilityMeasure (ℝ × ℝ)) (h : P.Initial μ) :
    ∃ S : CalibratedSolution A B μ, ∀ δ > 0, ∀ K > 0, ∀ r : ℝ, B.Allows r →
      LogRegular d.T (d.denominator S.p) δ K r := by
  obtain ⟨S,hS⟩ := calibrated_weak_existence_log A B μ h
  exact ⟨S,hS.log_regular⟩

example {d : Model} {P : Potential d} {D : Directions d} (A : Target d)
    (B : Bounds P D) (μ : ProbabilityMeasure (ℝ × ℝ)) (h : P.Initial μ)
    (ha : Autonomous d) (hu : FactorUnique d) :
    ∃ S : CalibratedSolution A B μ, StronglyRealizable.{0} S := by
  obtain ⟨S,_,hS⟩ := calibrated_strong_existence.{0} A B μ h ha hu
  exact ⟨S,hS⟩

example (H : Multiplicative) (A : Target H.model) (μ : ProbabilityMeasure (ℝ × ℝ))
    (h : Multiplicative.Initial μ 4)
    (hc : ∀ t ∈ Set.Icc 0 H.T, ∀ x, H.ρ (t,x) = H.ρ (t,0)) :
    ∃ (B : Bounds (H.potential (show (2:ℝ) < 4 by norm_num)) H.jet.dirs)
      (S : CalibratedSolution A B μ), StronglyRealizable.{0} S ∧
      Sobolev H.model (H.model.extended S.p) 1 (5/4) := by
  obtain ⟨B,_,S,_,hr,hs⟩ := H.calibrated_existence.{0} A (m := 4) (by norm_num) μ h
  exact ⟨B,S,hs hc,(hr 1 one_pos (5/4) (by norm_num) (by norm_num)).1⟩

#check LSV.Interval.calibrated_weak_existence
#check LSV.Interval.Direct.calibrated_weak_existence
#check LSV.Interval.calibrated_weak_existence_log
#check LSV.Interval.calibrated_strong_existence
#check LSV.Interval.Multiplicative.calibrated_existence
#print axioms LSV.Interval.calibrated_weak_existence_log
#print axioms LSV.Interval.calibrated_strong_existence
#print axioms LSV.Interval.Selected.same_law_unique
#print axioms LSV.Interval.Multiplicative.calibrated_existence
