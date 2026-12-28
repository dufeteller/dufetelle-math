/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PeriodicShortTimeSourceLocality

/-! Linear extension of short Sobolev coefficient paths in the scaled data spaces. -/

open MeasureTheory Set
open scoped BigOperators Ring

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev D (T : ℝ) (s : ℕ) := PeriodicContinuousDataIncrements T s

private noncomputable def scaledInitialPathExtension {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℝ} (hτ : 0 ≤ τ)
    (T : ℝ) (n : ℕ) (C : ℝ) :
    PiLp 1 (fun _ : Fin n => C(↥(Icc 0 τ), E)) →L[ℝ]
      PiLp 1 (fun _ : Fin n => C(↥(Icc 0 T), E)) :=
  C • (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin n => C(↥(Icc 0 T), E))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      (Analysis.continuousInitialIntervalExtension (E := E) hτ T).comp
        (PiLp.proj 1 (𝕜 := ℝ) (fun _ : Fin n => C(↥(Icc 0 τ), E)) i))

private theorem scaledInitialPathExtension_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ : ℝ} (hτ : 0 ≤ τ) (T : ℝ) (n : ℕ) (C₀ : ℝ)
    (d : PiLp 1 (fun _ : Fin n => C(↥(Icc 0 τ), E))) (i : Fin n) :
    (scaledInitialPathExtension hτ T n C₀ d) i =
      C₀ • Analysis.continuousInitialIntervalExtension hτ T (d i) := rfl

private theorem norm_scaledInitialPathExtension {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) (n : ℕ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (d : PiLp 1 (fun _ : Fin n => C(↥(Icc 0 τ), E))) :
    ‖scaledInitialPathExtension hτ T n C₀ d‖ = C₀ * ‖d‖ := by
  rw [PiLp.norm_eq_of_L1 (scaledInitialPathExtension hτ T n C₀ d),
    PiLp.norm_eq_of_L1 d, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scaledInitialPathExtension_apply, norm_smul, Real.norm_of_nonneg hC₀,
    Analysis.norm_continuousInitialIntervalExtension hτ hτT]

/-- Extend the physical paths continuously at their final value and adjust
for the norm scale on the auxiliary interval. -/
noncomputable def periodicEncodedInitialExtension {τ : ℝ} (hτ : 0 ≤ τ) (T : ℝ) (s : ℕ) :
    D τ s →L[ℝ] D T s :=
  scaledInitialPathExtension (E := periodicSobolevHn 1 1 (s+2)) hτ T 5
    (periodicContinuousDataScale T s / periodicContinuousDataScale τ s)

/-- Each component is the constant extension of that short path, with the
same ratio of the two normalization constants. -/
theorem periodicEncodedInitialExtension_apply {τ : ℝ} (hτ : 0 ≤ τ) (T : ℝ) {s : ℕ}
    (d : D τ s) (i : Fin 5) : (periodicEncodedInitialExtension hτ T s d) i =
      (periodicContinuousDataScale T s / periodicContinuousDataScale τ s) •
        Analysis.continuousInitialIntervalExtension hτ T (d i) :=
  scaledInitialPathExtension_apply (E := periodicSobolevHn 1 1 (s+2)) _ _ _ _ _ _

/-- Exact operator norm scaling on the extended data vectors. -/
theorem norm_periodicEncodedInitialExtension {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) {s : ℕ} (d : D τ s) :
    ‖periodicEncodedInitialExtension hτ T s d‖ =
      (periodicContinuousDataScale T s / periodicContinuousDataScale τ s) * ‖d‖ := by
  apply norm_scaledInitialPathExtension (E := periodicSobolevHn 1 1 (s+2)) hτ hτT 5
  unfold periodicContinuousDataScale
  positivity

private theorem analyticOnNhd_comp_of_norm_scaling {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] G) {c r : ℝ} (hc : 0 < c) (hnorm : ∀ e, ‖L e‖ = c * ‖e‖)
    {f : G → F} (hf : AnalyticOnNhd ℝ f (Metric.ball 0 r)) :
    AnalyticOnNhd ℝ (fun e => f (L e)) (Metric.ball 0 (r / c)) := by
  intro e he
  have he' : L e ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff, hnorm, mul_comm]
    exact (lt_div_iff₀ hc).mp (mem_ball_zero_iff.mp he)
  exact (hf (L e) he').comp (L.analyticAt e)

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 155000 in
/-- Analyticity on an auxiliary data ball pulls back to the short data
ball with the inverse ratio of the two normalization constants. -/
theorem analyticOnNhd_periodicEncodedInitialExtension {τ T : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} {f : D T s → F} (hf : AnalyticOnNhd ℝ f (Metric.ball 0 r)) :
    AnalyticOnNhd ℝ (fun e => f (periodicEncodedInitialExtension hτ T s e))
      (Metric.ball 0 (r / (periodicContinuousDataScale T s / periodicContinuousDataScale τ s))) := by
  let c := periodicContinuousDataScale T s / periodicContinuousDataScale τ s
  have hc : 0 < c := by dsimp only [c, periodicContinuousDataScale]; positivity
  let E : D τ s →L[ℝ] D T s := periodicEncodedInitialExtension hτ T s
  have hE (e : D τ s) : ‖E e‖ = c * ‖e‖ := norm_periodicEncodedInitialExtension hτ hτT e
  exact @analyticOnNhd_comp_of_norm_scaling (D τ s) (D T s) F
    (inferInstance : NormedAddCommGroup (D τ s)) (inferInstance : NormedSpace ℝ (D τ s))
    (inferInstance : NormedAddCommGroup (D T s)) (inferInstance : NormedSpace ℝ (D T s))
    _ _ E c r hc hE f hf

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 145000 in
/-- Decoding the extended data and restricting the algebra recovers the
original five short coefficient paths. -/
theorem periodicContinuousDataCoordinates_initialExtension {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T) {s : ℕ}
    [Fact (4 ≤ s)] (d : D τ s) (i : Fin 5) :
    periodicTimeAlgebraInitialRestriction (hτ := hτ) (hT := hτ.trans hτT) hτT
      (periodicContinuousDataCoordinates (hT := hτ.trans hτT) (periodicEncodedInitialExtension hτ T s d) i) =
        periodicContinuousDataCoordinates (hT := hτ) d i := by
  let L : PeriodicSobolevTimeAlgebra (hτ.trans hτT) s →ₐ[ℝ] PeriodicSobolevTimeAlgebra hτ s :=
    periodicTimeAlgebraInitialRestriction hτT
  let c := periodicContinuousDataScale T s
  let k := periodicContinuousDataScale τ s
  have hc : c ≠ 0 := by dsimp only [c,periodicContinuousDataScale]; positivity
  rw [periodicContinuousDataCoordinates_apply,periodicContinuousDataCoordinates_apply,
    periodicEncodedInitialExtension_apply,map_smul,map_smul,map_smul,smul_smul]
  rw [periodicContinuousDataToTimeAlgebra_initialExtension]
  change (c⁻¹ * (c/k)) • periodicContinuousDataToTimeAlgebra hτ s (d i) =
    k⁻¹ • periodicContinuousDataToTimeAlgebra hτ s (d i)
  have he : c⁻¹ * (c/k) = k⁻¹ := by rw [div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  rw [he]

private abbrev Z {T : ℝ} (hT : 0 ≤ T) (s : ℕ) := PeriodicSobolevTimeAlgebra hT s
private noncomputable abbrev X {T : ℝ} (hT : 0 ≤ T) (s : ℕ) :=
  periodicRenormalizedHigherEnergyGraph hT s

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 170000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restrict the trajectory and restore its continuous representation in
the renormalized graph of the shorter horizon. -/
noncomputable def periodicRenormalizedInitialGraphRestriction {τ T : ℝ}
    {hτ : 0 ≤ τ} {hT : 0 ≤ T} (hτT : τ ≤ T) (s : ℕ) [Fact (4 ≤ s)] :
    X hT s →L[ℝ] X hτ s :=
  (periodicRenormalizedHigherEnergyGraphEquiv hτ s).symm.toContinuousLinearMap.comp
    ((periodicHigherInitialGraphRestriction hτT s).comp (periodicRenormalizedToOriginal hT s))

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
private theorem periodicRenormalizedState_eq_original_coordinate {T : ℝ} {hT : 0 ≤ T}
    {s : ℕ} [Fact (4 ≤ s)] (u : X hT s) :
    periodicRenormalizedState hT s u =
      periodicHigherGraphToTimeAlgebra hT s (periodicRenormalizedToOriginal hT s u) := by
  let E := periodicRenormalizedHigherEnergyGraphEquiv hT s
  have h : periodicRenormalizedOfOriginal hT s (periodicRenormalizedToOriginal hT s u) = u := by
    apply E.injective
    exact periodicRenormalizedToOriginal_ofOriginal hT s _
  rw [← congrArg (periodicRenormalizedState hT s) h]
  rfl

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option backward.isDefEq.respectTransparency false in
/-- The state field in the restricted graph equals the restriction of the
original state field as an element of the time algebra. -/
theorem periodicRenormalizedState_initialRestriction {τ T : ℝ}
    {hτ : 0 ≤ τ} {hT : 0 ≤ T} (hτT : τ ≤ T) {s : ℕ} [Fact (4 ≤ s)] (u : X hT s) :
    periodicTimeAlgebraInitialRestriction hτT (periodicRenormalizedState hT s u) =
      periodicRenormalizedState hτ s (periodicRenormalizedInitialGraphRestriction hτT s u) := by
  let E := periodicRenormalizedHigherEnergyGraphEquiv hτ s
  let L : Z hT s →ₐ[ℝ] Z hτ s := periodicTimeAlgebraInitialRestriction hτT
  let v := periodicRenormalizedToOriginal hT s u
  let w := periodicHigherInitialGraphRestriction hτT s v
  let uτ := periodicRenormalizedInitialGraphRestriction (hτ := hτ) hτT s u
  let F := periodicHigherGraphToTimeAlgebra hτ s
  have h₀ := periodicRenormalizedState_eq_original_coordinate u
  have h₁ := periodicHigherGraphToTimeAlgebra_initialRestriction (hτ := hτ) (hT := hT) hτT v
  have h₂ := periodicRenormalizedState_eq_original_coordinate uτ
  have hw : periodicRenormalizedToOriginal hτ s uτ = w := E.apply_symm_apply w
  exact ((congrArg L h₀).trans h₁).trans ((congrArg F hw.symm).trans h₂.symm)

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 155000 in
set_option backward.isDefEq.respectTransparency false in
/-- The time derivative in the short graph is the restricted derivative
in the original graph. -/
theorem periodicRenormalizedRate_initialRestriction {τ T : ℝ}
    {hτ : 0 ≤ τ} {hT : 0 ≤ T} (hτT : τ ≤ T) {s : ℕ} [Fact (4 ≤ s)] (u : X hT s) :
    periodicRenormalizedRate hτ s (periodicRenormalizedInitialGraphRestriction hτT s u) =
      Analysis.initialIntervalLpRestriction (periodicSobolevHn 1 1 s) hτT
        (periodicRenormalizedRate hT s u) := by
  let E := periodicRenormalizedHigherEnergyGraphEquiv hτ s
  let w := periodicHigherInitialGraphRestriction hτT s (periodicRenormalizedToOriginal hT s u)
  exact congrArg (fun v : periodicHigherEnergyGraph 1 1 τ s => v.val.2) (E.apply_symm_apply w)

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option backward.isDefEq.respectTransparency false in
/-- Assemble the state and the five coefficients directly in the short
time algebra after restricting the state and decoding the short data. -/
theorem periodicContinuousSumIncrements_initialRestriction {τ T : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) {s : ℕ} [Fact (4 ≤ s)]
    (u : X (hτ.trans hτT) s) (d : D τ s) (i : Fin 6) :
    let L := periodicTimeAlgebraInitialRestriction (hτ := hτ) (hT := hτ.trans hτT) (s := s) hτT
    let K := periodicContinuousDataCoordinates (hT := hτ.trans hτT) (s := s)
    let Kτ := periodicContinuousDataCoordinates (hT := hτ) (s := s)
    L (periodicSumNormIncrements K (WithLp.toLp 1 (u, periodicEncodedInitialExtension hτ T s d)) i) =
      periodicSumNormIncrements Kτ
        (WithLp.toLp 1 (periodicRenormalizedInitialGraphRestriction (hτ := hτ) hτT s u, d)) i := by
  intro L K Kτ
  induction i using Fin.cases with
  | zero => exact periodicRenormalizedState_initialRestriction (hτ := hτ) hτT u
  | succ j => exact periodicContinuousDataCoordinates_initialExtension hτ hτT d j

end DufetelleMath.MathematicalFinance
