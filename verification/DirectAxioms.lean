/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct
import LSV.Corollaries

/-!
# Verification of the independent ambient moment proof

Both proofs return exactly the same data. The dependency check traverses
elaborated types and bodies in project modules, including private helpers.
-/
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
    if (`LSV.Direct).isPrefixOf modules[i] then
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
  if thms == 0 then throwError "No ambient moment proofs loaded"
  logInfo m!"Audited {count} declarations including {thms} theorems in {modCount} ambient moment modules"
  let root := `LSV.Interval.Direct.calibrated_weak_existence
  let old := `LSV.Interval.calibrated_weak_existence
  let some previous := env.find? old | throwError "Original theorem unavailable"
  let some result := env.find? root | throwError "New theorem unavailable"
  unless previous.type == result.type do
    throwError "The two existence statements differ"
  logInfo "Identical theorem types for the original and the ambient moment proofs"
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
  for name in [old, `LSV.Interval.calibrated_planar_existence,
      `LSV.Interval.calibrated_sobolev_existence, `LSV.Interval.calibrated_interior_existence,
      `LSV.Interval.calibrated_dissipative_existence, `LSV.Interval.calibrated_galerkin_existence,
      `LSV.Interval.calibrated_finite_existence, `LSV.Interval.finite_calibrated_system,
      `LSV.Interval.InteriorEquation.to_planar, `LSV.Interval.InteriorEquation.planar_balance] do
    unless env.contains name do throwError "Missing historical declaration {name}"
    if seen.contains name then throwError "The ambient proof depends on {name}"
  logInfo "No dependency on the earlier existence chain or the extension of the interior equation"
  for name in [`LSV.Interval.Direct.finite_system, `LSV.Interval.Direct.Basis.bounded_R,
      `LSV.Interval.Direct.evolution_limit, `LSV.Interval.Direct.entry,
      `LSV.Interval.Direct.Basis.moment_bound, `LSV.Interval.Bounds.plane_dissipation,
      `LSV.Interval.DensityLimit.plane_strong, `LSV.Interval.PlaneTest.Core.extend,
      `LSV.Interval.PlaneSequence.test_uniform, `LSV.Interval.PlaneSequence.uniform_laws,
      `LSV.Interval.PlaneSequence.calibration_of_uniform, `LSV.Interval.PlaneSequence.plane_sobolev,
      `LSV.Interval.InteriorEquation.superposition] do
    unless seen.contains name do throwError "Missing step {name}"
    logInfo m!"Verified proof dependency {name}"

open LSV.Interval MeasureTheory

example {d : Model} {P : Potential d} {D : Directions d} (A : Target d)
    (B : Bounds P D) (μ : ProbabilityMeasure (ℝ × ℝ)) (h : P.Initial μ) :
    Nonempty (CalibratedSolution A B μ) :=
  calibrated_weak_existence A B μ h

example {d : Model} {P : Potential d} {D : Directions d} (A : Target d)
    (B : Bounds P D) (μ : ProbabilityMeasure (ℝ × ℝ)) (h : P.Initial μ) :
    Nonempty (CalibratedSolution A B μ) :=
  Direct.calibrated_weak_existence A B μ h

#check LSV.Interval.Direct.calibrated_weak_existence
#print axioms LSV.Interval.Direct.finite_system
#print axioms LSV.Interval.PlaneSequence.uniform_laws
#print axioms LSV.Interval.Direct.planar_existence
#print axioms LSV.Interval.Direct.calibrated_weak_existence
#print axioms LSV.Interval.Direct.score_moments

/- Check the three applications with the new proof, keeping the
published corollaries and their original dependencies intact. -/
namespace DirectClients
open LSV.Interval.Corollaries
variable {d : Model} {s : Point → ℝ} {ν γ ω : ℝ}

example (A : Target d)
    {J : Sections d d.eta} (H : RealProfile J) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hx : Integrable (fun w => Real.exp w.1) (μ : Measure (ℝ × ℝ)))
    (hy : ∃ l : ℝ, 0 < l ∧
      Integrable (fun w => Real.exp (2*l*w.2^2)) (μ : Measure (ℝ × ℝ))) :
    Nonempty (Solution A μ 2) := by
  obtain ⟨l,hl,hy⟩ := hy
  obtain ⟨B,hB⟩ := H.bounds hl
  obtain ⟨S⟩ := LSV.Interval.Direct.calibrated_weak_existence A B μ (H.initial hl hx hy)
  exact ⟨⟨_,_,B,S,fun _ => Bounds.allows_infinite hB⟩⟩

private theorem positive_client (A : Target d)
    {J : Sections d s} (H : PositiveProfile J ν γ ω)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : PositiveInitial μ ν) :
    Nonempty (Solution A μ (2*ν/(ν+gStar γ ω))) := by
  let S := Powers.build H hμ
  obtain ⟨B,hB⟩ := H.bounds S
  obtain ⟨Z⟩ := LSV.Interval.Direct.calibrated_weak_existence A B μ S.admissible
  refine ⟨⟨_,_,B,Z,fun r => ?_⟩⟩
  have hg : 0 < gStar γ ω := zero_lt_one.trans_le (le_max_left _ _)
  have hn := hg.trans H.strict
  have h : 2*(ν/gStar γ ω)/(1+ν/gStar γ ω) = 2*ν/(ν+gStar γ ω) := by
    field_simp
    ring
  rw [Bounds.allows_finite hB,h]

example (H : HestonData) (A : Target H.model)
    (hi : 1 < H.index) (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : PositiveInitial μ H.index) :
    Nonempty (Solution A μ (2*H.index/(H.index+1))) := by
  simpa only [gStar,add_zero,max_self] using
    positive_client A (H.profile hi) μ hμ

end DirectClients
