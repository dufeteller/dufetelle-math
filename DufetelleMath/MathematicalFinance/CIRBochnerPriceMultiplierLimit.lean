/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.StrongTransposeLimit
import DufetelleMath.MathematicalFinance.CIRStationaryPricePathJetOrbits
import Foundations.Analysis.BochnerSquareDominatedConvergence
import Foundations.Analysis.BochnerBilinearMixed
import Foundations.MeasureTheory.LpTopMultiplierContinuity

/-! Strong Cauchy convergence for uniformly bounded multipliers on iterated L². -/

open Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option Elab.async false

namespace DufetelleMath.Analysis

open DufetelleMath.MeasureTheory

/-- Pairwise differences converge to zero in L² under one square-integrable
envelope. No measurability of a candidate limit is needed. -/
theorem cauchySeq_Lp_two_of_dominated_cauchy {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (u : ℕ → Lp X 2 μ) (F : ℕ → α → X)
    (v : Lp Y 2 μ) {K : ℝ} (hF : ∀ n, F n =ᵐ[μ] u n)
    (hB : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ K * ‖v x‖)
    (hC : ∀ᵐ x ∂μ, CauchySeq (fun n => F n x)) : CauchySeq u := by
  let g (x : α) := (K+K)^2 * ‖v x‖^2
  have hI : Integrable g μ := by
    have H := (Lp.memLp v).norm
    have hSq : Integrable (fun x => ‖v x‖ ^ 2) μ := by
      exact (H.integrable_mul H).congr (ae_of_all _ fun x => (sq ‖v x‖).symm)
    exact hSq.const_mul _
  have hZ : ∀ᵐ x ∂μ, (0 : Lp X 2 μ) x = 0 := Lp.coeFn_zero X 2 μ
  have hd : Tendsto (fun p : ℕ × ℕ => u p.1 - u p.2) atTop (𝓝 0) := by
    refine tendsto_Lp_two_of_dominated_convergence _ _ (fun p x => F p.1 x - F p.2 x)
      g ?_ hI (Eventually.of_forall ?_) ?_
    · intro p
      filter_upwards [hF p.1,hF p.2,Lp.coeFn_sub (u p.1) (u p.2)] with x h₁ h₂ hx
      exact (congrArg₂ (· - ·) h₁ h₂).trans hx.symm
    · intro p
      filter_upwards [hB p.1,hB p.2,hZ] with x h₁ h₂ hx
      rw [hx,sub_zero]
      have h := (norm_sub_le (F p.1 x) (F p.2 x)).trans (add_le_add h₁ h₂)
      rw [← add_mul] at h
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ 2)
    · filter_upwards [hC,hZ] with x hx h0
      rw [h0,tendsto_iff_dist_tendsto_zero]
      simpa only [dist_eq_norm,sub_zero] using cauchySeq_iff_tendsto_dist_atTop_0.mp hx
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [dist_eq_norm,norm_zero] using hd.norm

/-- Pointwise Cauchy coefficients act strongly Cauchy on each fixed spatial
pivot vector. -/
theorem cauchySeq_lpTopMultiplier_two_of_ae {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (a : ℕ → Lp ℝ ⊤ μ) {K : ℝ} (hB : ∀ n, ‖a n‖ ≤ K)
    (hC : ∀ᵐ z ∂μ, CauchySeq (fun n => a n z)) (v : Lp ℝ 2 μ) :
    CauchySeq (fun n => lpTopMultiplier μ 2 (a n) v) := by
  refine cauchySeq_Lp_two_of_dominated_cauchy _ (fun n z => a n z * v z) v (K := K) ?_ ?_ ?_
  · intro n
    exact (boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable (a n)) (ae_norm_le_Lp_top (a n)) v).symm
  · intro n
    filter_upwards [ae_norm_le_Lp_top (a n)] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hz.trans (hB n)) (norm_nonneg _)
  · filter_upwards [hC] with z hz
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hz
    exact (hl.mul_const (v z)).cauchySeq

/-- A common essential bound and pointwise Cauchy values suffice for strong
Cauchy convergence of the lifted multipliers on the time-space pivot. -/
theorem cauchySeq_bochnerBilinearMixed_lpTopMultiplier_two_of_ae
    {Z D : Type*} [MeasurableSpace Z] [MeasurableSpace D] {μ : Measure Z} {τ : Measure D}
    (a : ℕ → Lp (Lp ℝ ⊤ μ) ⊤ τ) {K : ℝ} (hB : ∀ n, ‖a n‖ ≤ K)
    (hC : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ, CauchySeq (fun n => a n t z)) (u : Lp (Lp ℝ 2 μ) 2 τ) :
    CauchySeq (fun n => bochnerBilinearMixed (lpTopMultiplier μ 2) (a n) u) := by
  let M := lpTopMultiplier μ 2
  refine cauchySeq_Lp_two_of_dominated_cauchy _ (fun n t => M (a n t) (u t)) u (K := K)
    (fun n => (bochnerBilinearMixed_ae M (a n) u).symm) ?_ ?_
  · intro n
    filter_upwards [ae_norm_le_boundedBochnerClass (a n)] with t ht
    exact ((M (a n t)).le_opNorm (u t)).trans (mul_le_mul_of_nonneg_right
      ((lpTopMultiplier_apply_norm_le (p := 2) (a n t)).trans (ht.trans (hB n))) (norm_nonneg _))
  · filter_upwards [hC,ae_all_iff.mpr (fun n => ae_norm_le_boundedBochnerClass (a n))] with t ht h
    exact cauchySeq_lpTopMultiplier_two_of_ae (fun n => a n t) (fun n => (h n).trans (hB n)) ht (u t)

/-- A real bounded coefficient acts symmetrically on the spatial L² pivot. -/
theorem inner_lpTopMultiplier_two {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (b : Lp ℝ ⊤ μ) (x y : Lp ℝ 2 μ) :
    ⟪lpTopMultiplier μ 2 b x, y⟫_ℝ = ⟪x, lpTopMultiplier μ 2 b y⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  have he (v : Lp ℝ 2 μ) : lpTopMultiplier μ 2 b v =ᵐ[μ] fun z => b z * v z :=
    boundedRealLpMultiplier_ae (Lp.aestronglyMeasurable b) (ae_norm_le_Lp_top b) v
  filter_upwards [he x,he y] with z hx hy
  rw [hx,hy,Real.inner_apply,Real.inner_apply]
  ring

/-- Symmetry of real multiplication is preserved by Bochner lifting. -/
theorem inner_bochnerBilinearMixed_lpTopMultiplier_two
    {Z D : Type*} [MeasurableSpace Z] [MeasurableSpace D] {μ : Measure Z} {τ : Measure D}
    (a : Lp (Lp ℝ ⊤ μ) ⊤ τ) (x y : Lp (Lp ℝ 2 μ) 2 τ) :
    ⟪bochnerBilinearMixed (lpTopMultiplier μ 2) a x, y⟫_ℝ =
      ⟪x, bochnerBilinearMixed (lpTopMultiplier μ 2) a y⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [bochnerBilinearMixed_ae (lpTopMultiplier μ 2) a x,
    bochnerBilinearMixed_ae (lpTopMultiplier μ 2) a y] with t hx hy
  rw [hx,hy]
  exact inner_lpTopMultiplier_two (a t) (x t) (y t)

/-- The lifted operator has norm at most the essential coefficient bound. -/
theorem norm_bochnerBilinearMixed_lpTopMultiplier_two_le
    {Z D : Type*} [MeasurableSpace Z] [MeasurableSpace D] {μ : Measure Z} {τ : Measure D}
    (a : Lp (Lp ℝ ⊤ μ) ⊤ τ) :
    ‖bochnerBilinearMixed (p := 2) (lpTopMultiplier μ 2) a‖ ≤ ‖a‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) ?_
  intro u
  have hM (q : Lp ℝ ⊤ μ) (v : Lp ℝ 2 μ) :
      ‖lpTopMultiplier μ 2 q v‖ ≤ 1 * ‖q‖ * ‖v‖ := by
    rw [one_mul]
    exact (lpTopMultiplier μ 2 q).le_of_opNorm_le (lpTopMultiplier_apply_norm_le q) v
  simpa only [one_mul] using norm_bochnerBilinearMixed_le (lpTopMultiplier μ 2) zero_le_one hM a u

/-- The spatial symmetry and the two dominated convergence arguments give
a strong limit on the pivot and its continuous dual simultaneously. -/
theorem exists_strongTransposeLimit_bochnerBilinearMixed_lpTopMultiplier_two_of_ae
    {Z D : Type*} [MeasurableSpace Z] [MeasurableSpace D] {μ : Measure Z} {τ : Measure D}
    (a : ℕ → Lp (Lp ℝ ⊤ μ) ⊤ τ) {K : ℝ} (hB : ∀ n, ‖a n‖ ≤ K)
    (hC : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ, CauchySeq (fun n => a n t z)) :
    ∃ B : Lp (Lp ℝ 2 μ) 2 τ →L[ℝ] Lp (Lp ℝ 2 μ) 2 τ, ‖B‖ ≤ K ∧
      HasStrongTransposeLimit (fun n => bochnerBilinearMixed (lpTopMultiplier μ 2) (a n)) B :=
  exists_strongTransposeLimit_of_symmetric
    (fun n => bochnerBilinearMixed (p := 2) (lpTopMultiplier μ 2) (a n))
    ((norm_nonneg _).trans (hB 0))
    (fun n => (norm_bochnerBilinearMixed_lpTopMultiplier_two_le (a n)).trans (hB n))
    (cauchySeq_bochnerBilinearMixed_lpTopMultiplier_two_of_ae a hB hC)
    (fun n => inner_bochnerBilinearMixed_lpTopMultiplier_two (a n))

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance

open Set DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool) (hT : 0 ≤ T)

local notation "Θ" => Icc (0 : ℝ) T
local notation "A" => C(Θ, BoundedContinuousFunction ℝ ℝ)
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (Lp H 2 τ : Type)
local notation "B[" b "]" =>
  cirBochnerPriceCoefficientWeight hν hr j heavy hT (cirBoundedPriceCoefficientPath j b)

/-- Multiplication of a time-dependent CIR pivot vector by the lifted physical
price coefficient. -/
noncomputable def cirBochnerBoundedPriceMultiplier (b : A) : V →L[ℝ] V :=
  bochnerBilinearMixed (lpTopMultiplier μ 2) B[b]

local notation "M[" b "]" => cirBochnerBoundedPriceMultiplier hν hr j heavy hT b

/-- The uniform coefficient bound controls the multiplier at both weights. -/
theorem norm_cirBochnerBoundedPriceMultiplier_le (b : A) : ‖M[b]‖ ≤ ‖b‖ := by
  exact (norm_bochnerBilinearMixed_lpTopMultiplier_two_le B[b]).trans
    ((norm_cirBochnerPriceCoefficientWeight_le hν hr j heavy hT _).trans
      (norm_cirBoundedPriceCoefficientPath_le j b))

/-- Pointwise Cauchy convergence with a common bound is sufficient at all
dates and prices, without a uniform convergence requirement. -/
theorem cauchySeq_cirBochnerBoundedPriceMultiplier_of_pointwise_cauchy
    (b : ℕ → A) {K : ℝ} (hB : ∀ n, ‖b n‖ ≤ K)
    (hC : ∀ t x, CauchySeq (fun n => b n t x)) (u : V) :
    CauchySeq (fun n => M[b n] u) := by
  let a (n : ℕ) := B[b n]
  refine cauchySeq_bochnerBilinearMixed_lpTopMultiplier_two_of_ae a (K := K) ?_ ?_ u
  · intro n
    exact ((norm_cirBochnerPriceCoefficientWeight_le hν hr j heavy hT _).trans
      (norm_cirBoundedPriceCoefficientPath_le j (b n))).trans (hB n)
  · filter_upwards [ae_all_iff.mpr (fun n =>
      cirBochnerBoundedPriceCoefficientPath_ae hν hr j heavy hT (b n))] with t ht
    filter_upwards [ae_all_iff.mpr ht] with z hz
    have e : (fun n => a n t z) = (fun n => b n (projIcc 0 T hT t) z.1) :=
      funext fun n => hz n
    rw [e]
    exact hC _ _

/-- Strong Cauchy convergence for every fixed time-space vector when the
bounded price paths converge pointwise to a possibly non-continuous field. -/
theorem cauchySeq_cirBochnerBoundedPriceMultiplier_of_pointwise
    (b : ℕ → A) {K : ℝ} (hB : ∀ n, ‖b n‖ ≤ K) {ρ : Θ → ℝ → ℝ}
    (hρ : ∀ t x, Tendsto (fun n => b n t x) atTop (𝓝 (ρ t x))) (u : V) :
    CauchySeq (fun n => M[b n] u) :=
  cauchySeq_cirBochnerBoundedPriceMultiplier_of_pointwise_cauchy hν hr j heavy hT b hB
    (fun t x => (hρ t x).cauchySeq) u

/-- The real CIR price multiplier is symmetric on the time-space pivot. -/
theorem inner_cirBochnerBoundedPriceMultiplier (b : A) (x y : V) :
    ⟪M[b] x,y⟫_ℝ = ⟪x,M[b] y⟫_ℝ :=
  inner_bochnerBilinearMixed_lpTopMultiplier_two B[b] x y

/-- The strong limit acts on both the CIR time-space pivot and its dual,
with the original coefficient bound. -/
theorem exists_cirBochnerBoundedPriceMultiplier_strongTransposeLimit_of_pointwise
    (b : ℕ → A) {K : ℝ} (hB : ∀ n, ‖b n‖ ≤ K) {ρ : Θ → ℝ → ℝ}
    (hρ : ∀ t x, Tendsto (fun n => b n t x) atTop (𝓝 (ρ t x))) :
    ∃ L : V →L[ℝ] V, ‖L‖ ≤ K ∧ HasStrongTransposeLimit (fun n => M[b n]) L :=
  exists_strongTransposeLimit_of_symmetric (fun n => M[b n]) ((norm_nonneg (b 0)).trans (hB 0))
    (fun n => (norm_cirBochnerBoundedPriceMultiplier_le hν hr j heavy hT (b n)).trans (hB n))
    (cauchySeq_cirBochnerBoundedPriceMultiplier_of_pointwise hν hr j heavy hT b hB hρ)
    (fun n => inner_cirBochnerBoundedPriceMultiplier hν hr j heavy hT (b n))

end DufetelleMath.MathematicalFinance
