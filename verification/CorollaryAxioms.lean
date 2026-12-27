/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries

/-! Audit the new applications in isolation, including generated declarations.
Check proof terms so an accidental substitution of an older proof is detected. -/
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
    if (`LSV.Corollaries).isPrefixOf modules[i] then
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
  if thms == 0 then throwError "No corollary proofs loaded"
  logInfo m!"Audited {count} declarations including {thms} theorems in {modCount} corollary modules"
  let real := `LSV.Interval.Corollaries.real_calibrated_weak_existence
  let positive := `LSV.Interval.Corollaries.positive_factor_calibrated_weak_existence
  let heston := `LSV.Interval.Corollaries.heston_calibrated_weak_existence
  let general := `LSV.Interval.calibrated_weak_existence
  for (name, parent) in [(real, general), (positive, general), (heston, positive)] do
    let some info := env.find? name | throwError "Missing {name}"
    let some proof := info.value? (allowOpaque := true) | throwError "Missing proof of {name}"
    unless proof.getUsedConstants.contains parent do
      throwError "The proof of {name} lost its direct application of {parent}"
    logInfo m!"{name} directly applies {parent}"
  for name in [`LSV.OriginalLSVCoefficientValues.calibrated_weak_existence,
               `LSV.PositiveFactor.positive_factor_calibrated_weak_existence_core,
               `LSV.Heston.heston_calibrated_weak_existence] do
    if env.contains name then
      throwError "Historical application {name} in the focused import"

open LSV.Interval LSV.Interval.Clock LSV.Interval.Corollaries MeasureTheory

example {d : Model} (A : Target d) {J : Sections d d.eta} (H : RealProfile J) (x y : ℝ) :
    Nonempty (Solution A (pointLaw x y) 2) :=
  real_calibrated_weak_existence A H _ (point_integrable x y _)
    ⟨1,one_pos,point_integrable x y _⟩

example {d : Model} (A : Target d) {s : Point → ℝ} {J : Sections d s} {ν γ ω : ℝ}
    (H : PositiveProfile J ν γ ω) (x y : ℝ) (hy : 0 < y) :
    Nonempty (Solution A (pointLaw x y) (2*ν/(ν+gStar γ ω))) :=
  positive_factor_calibrated_weak_existence A H _ (.point ν x hy)

example (H : HestonData) (A : Target H.model) (hi : 1 < H.index)
    (x y : ℝ) (hy : 0 < y) :
    Nonempty (Solution A (pointLaw x y) (2*H.index/(H.index+1))) :=
  heston_calibrated_weak_existence H A hi _ (.point H.index x hy)

example (H : HestonData) (p : Cylinder → ℝ) (t x y : ℝ) :
    H.model.effective p ((t,x),y) = H.a (t,x)*y / H.model.denominator p (t,x) ∧
    H.model.b (t,x,y) = H.κ t * (H.θ t - y) ∧
    H.model.eta (t,x,y) = H.ξ t * Real.sqrt y ∧
    H.model.rho (t,x,y) = H.ρ t := ⟨rfl,rfl,rfl,rfl⟩

example (H : HestonData) {A : Target H.model} {μ : ProbabilityMeasure (ℝ × ℝ)}
    (S : Solution A μ (2*H.index/(H.index+1))) :
    (∀ᵐ z ∂(S.selected.law : Measure (Paths H.model.T)), ∀ t, 0 < (z t).2) ∧
    ExactMoment H.model S.selected.p S.selected.law ∧
    (∀ t : Set.Icc (0:ℝ) H.model.T,
      (S.selected.law : Measure (Paths H.model.T)).map (fun z => (z t).1) =
        (S.selected.target.Q t.val : Measure ℝ)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 1 < r → r < 2*H.index/(H.index+1) →
      Sobolev H.model (H.model.extended S.selected.p) δ r) :=
  ⟨S.selected.nonexit,S.selected.exact,S.selected.calibration,
    fun _ hδ _ hr hu => S.regularity hδ hr hu⟩

#check LSV.Interval.Corollaries.real_calibrated_weak_existence
#print axioms LSV.Interval.Corollaries.real_calibrated_weak_existence
#check LSV.Interval.Corollaries.positive_factor_calibrated_weak_existence
#print axioms LSV.Interval.Corollaries.positive_factor_calibrated_weak_existence
#check LSV.Interval.Corollaries.heston_calibrated_weak_existence
#print axioms LSV.Interval.Corollaries.heston_calibrated_weak_existence
