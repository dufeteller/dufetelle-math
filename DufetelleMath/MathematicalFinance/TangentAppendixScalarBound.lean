/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixScalarEnergy
import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra

/-! Explicit bounds for the scalar price component and the Appendix A
inverse estimate in the renormalized Section 5 norm. -/

open Filter LSV LSV.CommonMarginal MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev H (k : ℕ) := periodicSobolevHn 1 1 k
private noncomputable abbrev μ (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)
private abbrev Cell := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

private noncomputable abbrev X (T : ℝ) (s : ℕ) := periodicHigherEnergyGraph 1 1 T s
private noncomputable abbrev Y (T : ℝ) (s : ℕ) := Lp (H s) 2 (μ T)

set_option maxHeartbeats 1300000 in
/-- The higher scalar spatial generator is bounded by the local-variance
multiplier. Both horizontal derivatives and the restriction have norm at
most one. -/
theorem norm_tangentHigherScalarPriceSpatialOperator_le (s : ℕ) (d : TorusLSVData)
    (hx : d.Lx = 1) (B : ℝ) (hB : 0 ≤ B)
    (hjets : ∀ (α : PeriodicDerivativeIndex (s + 2)) (z : Cell),
      ‖mixedPartial (α.val.1.val,α.val.2.val) (tangentScalarPriceVariance d hx).val z.val‖ ≤ B) :
    ‖tangentHigherScalarPriceSpatialOperator s d hx‖ ≤ (2 : ℝ)^(s+2) * B := by
  let v : H (s+2) →L[ℝ] H (s+2) := periodicUnitSobolevMultiplier (s+2) (tangentScalarPriceVariance d hx)
  let Dx := periodicSobolevHnDx 1 1 (s+1)
  let R := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  let D := periodicSobolevHnDx 1 1 s
  let C := (2 : ℝ)^(s+2) * B
  have hn : 0 ≤ C := mul_nonneg (by positivity) hB
  have hV : ‖v‖ ≤ C := norm_periodicUnitSobolevMultiplier_le_of_jet_bound (s+2) _ B hB hjets
  refine (tangentHigherScalarPriceSpatialOperator s d hx).opNorm_le_bound hn fun u => ?_
  have hhalf : ‖(1/2 : ℝ) • (Dx (v u) + R (v u))‖ ≤ ‖v u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    have h := (norm_add_le (Dx (v u)) (R (v u))).trans
      (add_le_add (norm_periodicSobolevHnDx_apply_le 1 1 (s+1) (v u))
        (norm_periodicSobolevHnRestrict_apply_le 1 1 (Nat.le_succ (s+1)) (v u)))
    linarith only [h]
  change ‖-D ((1/2 : ℝ) • (Dx (v u) + R (v u)))‖ ≤ C * ‖u‖
  rw [norm_neg]
  exact ((norm_periodicSobolevHnDx_apply_le 1 1 s _).trans hhalf).trans
    ((v.le_opNorm u).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg u)))

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform local-variance bounds give the explicit Appendix A
constant for the scalar price equation on the lifted marginal graph. -/
theorem tangentAppendixClosedScalarGraph_strong_bound {T a₀ : ℝ} (hT : 0 ≤ T) (ha₀ : 0 < a₀) (s : ℕ)
    (d : ℝ → TorusLSVData) (hx : ∀ t, (d t).Lx = 1)
    (ha : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ (d t).a x)
    (B₀ B₁ : ℕ → ℕ → ℝ)
    (hB₀ : ∀ t ∈ Icc 0 T, ∀ i j, i+j ≤ s+1 → ∀ z ∈ Cell,
      |mixedPartial (i,j) (tangentScalarPriceSmoothCoefficients (d t)).1 z| ≤ B₀ i j)
    (hB₁ : ∀ t ∈ Icc 0 T, ∀ i j, i+j ≤ s+1 → ∀ z ∈ Cell,
      |mixedPartial (i,j) (tangentScalarPriceSmoothCoefficients (d t)).2 z| ≤ B₁ i j)
    (hR : 0 ≤ tangentScalarPriceRemainderBudget (s+1) B₀ B₁)
    (Bᵥ : ℝ) (hBᵥ : 0 ≤ Bᵥ)
    (hjets : ∀ t ∈ Icc 0 T, ∀ (α : PeriodicDerivativeIndex (s+2)) (z : ↥Cell),
      ‖mixedPartial (α.val.1.val,α.val.2.val) (tangentScalarPriceVariance (d t) (hx t)).val z.val‖ ≤ Bᵥ)
    (u : periodicHigherEnergyGraph 1 1 T s) (f : Lp (H s) 2 (μ T))
    (hf : ∀ᵐ t ∂μ T,
      f t = tangentHigherScalarPriceSpatialOperator s (d t) (hx t) (u.val.1 t) + u.val.2 t)
    (hu : ∀ᵐ t ∂μ T, periodicHigherFibreProjection (s+2) (u.val.1 t) = u.val.1 t) :
    let k := s+1
    let g := a₀/2
    let K := tangentScalarPriceRemainderBudget k B₀ B₁ + 2 * tangentAppendixSourceFactor k
    let L := 4 * (K + K^2/g + 1)
    let S := L * Real.exp (L*T)
    let Cᵤ := T*S + L*(1+T*S)/g
    let Kₗ := (2 : ℝ)^(s+2) * Bᵥ
    periodicHigherGraphSumNorm hT s u ≤ (1 + (1 + Kₗ) * Real.sqrt Cᵤ + Real.sqrt S) * ‖f‖ := by
  intro k g K L S Cᵤ Kₗ
  let R : H (s+2) →L[ℝ] H (s+1) := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  let tr := periodicHigherContinuousTrace hT s u
  let A (t : ℝ) := tangentAppendixClosedStateNorm k (tr (Analysis.clampTimeInterval hT t))
  let D (t : ℝ) := tangentAppendixClosedGradientNorm k (u.val.1 t)
  let F (t : ℝ) := ‖f t‖
  let E (t : ℝ) := A t ^ 2
  let e (t : ℝ) := 2 * tangentAppendixClosedSourceTest tangentContinuationAnchorData s (u.val.1 t) (u.val.2 t)
  have he := tangentAppendixClosedUnweightedEnergy_eq_integral_on_graph hT s u
  have ep : ∀ t ∈ Icc 0 T, E t = ∫ r in 0..t, e r := he.2
  have ie : IntervalIntegrable e volume 0 T := he.1
  have cE : ContinuousOn E (Icc 0 T) :=
    (((continuous_tangentAppendixClosedStateNorm k).comp (tr.continuous.comp
      (Analysis.clampTimeInterval hT).continuous)).pow 2).continuousOn
  have iD : IntervalIntegrable (fun t => D t ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (integrable_tangentAppendixClosedGradientNorm_sq k (Lp.memLp u.val.1))
  have iF : IntervalIntegrable (fun t => F t ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ((Lp.memLp f).norm.integrable_sq)
  have htrace : ∀ᵐ t ∂μ T, tr (Analysis.clampTimeInterval hT t) = R (u.val.1 t) :=
    (periodicHigherContinuousTrace_spec hT s u).2
  have hbal : ∀ᵐ t ∂μ T, e t / 2 + g * D t ^ 2 ≤
      K * (A t ^ 2 + A t * D t + (A t + D t) * F t) := by
    filter_upwards [hf, hu, htrace, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc]
      with t hft hut ht hmem
    have him := Ioc_subset_Icc_self hmem
    have hb := tangentAppendixClosedScalarRate_le s (d t) (hx t) (u.val.1 t) hut
      (f t) (u.val.2 t) hft a₀ (ha t him) B₀ B₁ (hB₀ t him) (hB₁ t him) hR
    have hEt : e t / 2 = tangentAppendixClosedSourceTest tangentContinuationAnchorData s (u.val.1 t) (u.val.2 t) := by
      change 2 * _ / 2 = _
      ring
    have hAt : A t = tangentAppendixClosedStateNorm k (R (u.val.1 t)) :=
      congrArg (tangentAppendixClosedStateNorm k) ht
    rw [hEt, hAt]
    exact hb
  have hK : 0 ≤ K := add_nonneg hR (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hg : 0 < g := half_pos ha₀
  have hL : 0 ≤ L := by
    change 0 ≤ 4 * (K + K^2/g + 1)
    positivity
  have hS : 0 ≤ S := mul_nonneg hL (Real.exp_nonneg _)
  have hCᵤ : 0 ≤ Cᵤ := by
    change 0 ≤ T*S + L*(1+T*S)/g
    positivity
  have hN : (∫ t in (0 : ℝ)..T, F t ^ 2) = ‖f‖^2 := by
    rw [intervalIntegral.integral_of_le hT]
    exact Analysis.integral_sq_norm_lp f
  have hb := Analysis.dissipative_energy_bounds_of_integral_budget hT hK hg zero_lt_one E A D F e
    cE iD iF ie (fun t _ => (one_mul (E t)).symm.le) ep hbal
  have haBound : ∀ t ∈ Icc 0 T, A t^2 ≤ 1 * S * ‖f‖^2 := by
    simpa only [mul_one, one_mul, hN, S, L] using hb.1
  have hdBound : (∫ t in 0..T, D t^2) ≤ L*(1+T*1*S)*‖f‖^2/g := by
    simpa only [mul_one, one_mul, hN, S, L] using hb.2
  have sq := tangentAppendixClosedGraph_squared_bounds_of_energy hT s u
    (mul_nonneg (mul_nonneg (le_of_lt (one_pos : (0 : ℝ) < 1)) hS) (sq_nonneg ‖f‖)) haBound hdBound
  have htrSq : ‖tr‖^2 ≤ S * ‖f‖^2 := by simpa only [one_mul] using sq.1
  have hvSq : ‖u.val.1‖^2 ≤ Cᵤ * ‖f‖^2 := by simpa only [mul_one, Cᵤ] using sq.2
  have hv := Real.le_sqrt_of_sq_le hvSq
  have htr := Real.le_sqrt_of_sq_le htrSq
  rw [Real.sqrt_mul hCᵤ, Real.sqrt_sq (norm_nonneg f)] at hv
  rw [Real.sqrt_mul hS, Real.sqrt_sq (norm_nonneg f)] at htr
  let z := f - u.val.2
  have hZ : ‖z‖ ≤ Kₗ * ‖u.val.1‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub f u.val.2, hf,
      ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t hz hft hmem
    have hzt : z t = tangentHigherScalarPriceSpatialOperator s (d t) (hx t) (u.val.1 t) := by
      change z t = f t - u.val.2 t at hz
      rw [hz, hft, add_sub_cancel_right]
    rw [hzt]
    apply ((tangentHigherScalarPriceSpatialOperator s (d t) (hx t)).le_opNorm _).trans
    exact mul_le_mul_of_nonneg_right
      (norm_tangentHigherScalarPriceSpatialOperator_le s (d t) (hx t) Bᵥ hBᵥ (hjets t (Ioc_subset_Icc_self hmem)))
      (norm_nonneg _)
  have htD : ‖u.val.2‖ ≤ ‖f‖ + Kₗ * ‖u.val.1‖ := calc
    ‖u.val.2‖ = ‖f - z‖ := congrArg (fun y : Lp (H s) 2 (μ T) => ‖y‖) (sub_sub_cancel f u.val.2).symm
    _ ≤ ‖f‖ + ‖z‖ := norm_sub_le f z
    _ ≤ _ := add_le_add le_rfl hZ
  have hKₗ : 0 ≤ Kₗ := mul_nonneg (by positivity) hBᵥ
  calc
    periodicHigherGraphSumNorm hT s u ≤
        Real.sqrt Cᵤ * ‖f‖ + Real.sqrt S * ‖f‖ + (‖f‖ + Kₗ * (Real.sqrt Cᵤ * ‖f‖)) :=
      add_le_add (add_le_add hv htr) (htD.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hKₗ)))
    _ = _ := by ring

set_option maxHeartbeats 2900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit scalar bound applies to the actual price marginal of
a physical parabolic trajectory and its projected source. -/
theorem tangentAppendixClosedPhysicalMarginal_strong_bound {Pth : Type*}
    [TopologicalSpace Pth] [FirstCountableTopology Pth] [LocallyCompactSpace Pth]
    {T a₀ : ℝ} (hT : 0 ≤ T) (ha₀ : 0 < a₀) (s : ℕ)
    (d₀ : Pth × ↥(Icc 0 T) → TorusLSVData)
    (hx₀ : ∀ q, (d₀ q).Lx = 1) (hy₀ : ∀ q, (d₀ q).Ly = 1)
    (hd₀ : TangentHigherPrimitiveContinuity (s+2) d₀) (p : Pth)
    (B₀ B₁ : ℕ → ℕ → ℝ) (Bᵥ : ℝ) (hBᵥ : 0 ≤ Bᵥ)
    (hR : 0 ≤ tangentScalarPriceRemainderBudget (s+1) B₀ B₁) :
    let q (t : ℝ) := (p, Analysis.clampTimeInterval hT t)
    ∀ (_ha : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ (d₀ (q t)).a x)
    (_hB₀ : ∀ t ∈ Icc 0 T, ∀ i j, i+j ≤ s+1 → ∀ z ∈ Cell,
      |mixedPartial (i,j) (tangentScalarPriceSmoothCoefficients (d₀ (q t))).1 z| ≤ B₀ i j)
    (_hB₁ : ∀ t ∈ Icc 0 T, ∀ i j, i+j ≤ s+1 → ∀ z ∈ Cell,
      |mixedPartial (i,j) (tangentScalarPriceSmoothCoefficients (d₀ (q t))).2 z| ≤ B₁ i j)
    (_hjets : ∀ t ∈ Icc 0 T, ∀ (α : PeriodicDerivativeIndex (s+2)) (z : ↥Cell),
      ‖mixedPartial (α.val.1.val,α.val.2.val) (tangentScalarPriceVariance (d₀ (q t)) (hx₀ (q t))).val z.val‖ ≤ Bᵥ)
    (u : periodicHigherEnergyGraph 1 1 T s),
    let f := (periodicHigherFibreProjection s).compLpL 2 (μ T)
      (tangentHigherPhysicalParabolicOperator hT s d₀ hx₀ hy₀ hd₀ p u)
    let k := s+1
    let g := a₀/2
    let K := tangentScalarPriceRemainderBudget k B₀ B₁ + 2 * tangentAppendixSourceFactor k
    let L := 4 * (K + K^2/g + 1)
    let S := L * Real.exp (L*T)
    let Cᵤ := T*S + L*(1+T*S)/g
    let Kₗ := (2 : ℝ)^(s+2) * Bᵥ
    periodicHigherGraphSumNorm hT s (periodicHigherEnergyFibreProjection T s u) ≤
      (1 + (1 + Kₗ) * Real.sqrt Cᵤ + Real.sqrt S) * ‖f‖ := by
  intro q ha hB₀ hB₁ hjets u f k g K L S Cᵤ Kₗ
  let l := periodicHigherEnergyFibreProjection T s u
  let d (t : ℝ) := d₀ (q t)
  let hx (t : ℝ) : (d t).Lx = 1 := hx₀ (q t)
  have he : ∀ᵐ t ∂μ T, f t = tangentHigherScalarPriceSpatialOperator s (d t) (hx t) (l.val.1 t) + l.val.2 t :=
    tangentHigherPhysicalParabolicOperator_project_ae hT s d₀ hx₀ hy₀ hd₀ p u
  have hfixed : ∀ᵐ t ∂μ T, periodicHigherFibreProjection (s+2) (l.val.1 t) = l.val.1 t := by
    filter_upwards [periodicHigherEnergyFibreProjection_value_ae T s u] with t ht
    change l.val.1 t = periodicHigherFibreProjection (s+2) (u.val.1 t) at ht
    rw [ht, periodicHigherFibreProjection_idempotent]
  exact tangentAppendixClosedScalarGraph_strong_bound hT ha₀ s d hx ha B₀ B₁ hB₀ hB₁ hR Bᵥ hBᵥ hjets l f he hfixed

set_option maxHeartbeats 1500000 in
/-- The state and continuous trace of a higher graph trajectory give
an element of the renormalized Section 5 time algebra. -/
noncomputable def periodicHigherGraphToTimeAlgebra {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (u : X T s) :
    PeriodicSobolevTimeAlgebra hT s := by
  let R : H (s+2) →L[ℝ] H (s+1) := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
  let tr := periodicHigherContinuousTrace hT s u
  exact ⟨⟨(tr,u.val.1), (Analysis.mem_timeContinuousImageGraph_iff hT R tr u.val.1).mpr
    (periodicHigherContinuousTrace_spec hT s u).2⟩⟩

/-- Only the state and trace receive the Section 5 algebra scaling. -/
noncomputable def periodicHigherRenormalizedGraphNorm {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (u : X T s) : ℝ :=
  ‖periodicHigherGraphToTimeAlgebra hT s u‖ + ‖u.val.2‖

set_option maxHeartbeats 1700000 in
/-- The unscaled graph sum gives the bound in the renormalized norm
with the common Section 5 scaling factor. -/
theorem periodicHigherRenormalizedGraphNorm_le {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (u : X T s) :
    periodicHigherRenormalizedGraphNorm hT s u ≤
      (4 * (2 : ℝ) ^ (s+2)) * periodicHigherGraphSumNorm hT s u := by
  have hC : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ (s+2) :=
    (show (1 : ℝ) ≤ 4 * 1 by norm_num).trans
      (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num))
  have hd : ‖u.val.2‖ ≤ (4 * (2 : ℝ) ^ (s+2)) * ‖u.val.2‖ := by
    exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  unfold periodicHigherRenormalizedGraphNorm
  rw [PeriodicSobolevTimeAlgebra.norm_eq]
  let tr := periodicHigherContinuousTrace hT s u
  let C := 4 * (2 : ℝ)^(s+2)
  change C * (‖tr‖ + ‖u.val.1‖) + ‖u.val.2‖ ≤ C * (‖u.val.1‖ + ‖tr‖ + ‖u.val.2‖)
  exact (add_le_add le_rfl hd).trans_eq (by ring)

set_option maxHeartbeats 2600000 in
/-- Appendix A's reconstructed inverse estimate in the renormalized
Section 5 graph norm. -/
theorem tangentAppendixClosedGraph_inverse_renormalized_bound_of_marginal {T Bₐ Bᵤ K : ℝ}
    (hT : 0 ≤ T) (s : ℕ) (L : X T s →L[ℝ] Y T s) (hInv : L.IsInvertible)
    (hL : ‖L‖ ≤ K) (hBₐ : 0 ≤ Bₐ) (hBᵤ : 0 ≤ Bᵤ)
    (hscalar : ∀ u, periodicHigherGraphSumNorm hT s (periodicHigherEnergyFibreProjection T s u) ≤
      Bₐ * ‖(periodicHigherFibreProjection s).compLpL 2 (μ T) (L u)‖)
    (hzero : ∀ u : X T s, (∀ᵐ t ∂μ T, periodicHigherFibreProjection (s+2) (u.val.1 t) = 0) →
      periodicHigherGraphSumNorm hT s u ≤ Bᵤ * ‖L u‖)
    (f : Y T s) :
    periodicHigherRenormalizedGraphNorm hT s (L.inverse f) ≤
      ((4 * (2 : ℝ)^(s+2)) * (Bₐ + Bᵤ * (1 + K * Bₐ))) * ‖f‖ := by
  have h := tangentAppendixClosedGraph_inverse_sum_bound_of_marginal hT s L hInv hL hBₐ hBᵤ hscalar hzero f
  calc
    _ ≤ (4 * (2 : ℝ)^(s+2)) * periodicHigherGraphSumNorm hT s (L.inverse f) :=
      periodicHigherRenormalizedGraphNorm_le hT s (L.inverse f)
    _ ≤ (4 * (2 : ℝ)^(s+2)) * ((Bₐ + Bᵤ * (1 + K * Bₐ)) * ‖f‖) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end DufetelleMath.MathematicalFinance
