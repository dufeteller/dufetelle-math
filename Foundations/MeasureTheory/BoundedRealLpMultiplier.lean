/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Real essentially bounded multipliers on (L^p). -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {b : Z → ℝ} {B : ℝ}

omit [Fact (1 ≤ p)] in
private theorem bounded_mul_memLp (hb : AEStronglyMeasurable b μ)
    (hB : ∀ᵐ z ∂μ, ‖b z‖ ≤ B) (u : Lp ℝ p μ) :
    MemLp (fun z => b z * u z) p μ :=
  (Lp.memLp u).of_le_mul (hb.mul (Lp.aestronglyMeasurable u)) (hB.mono fun z hz => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))

/-- Multiplication by an essentially bounded real coefficient on the actual
equivalence classes of (L^p). -/
noncomputable def boundedRealLpMultiplier (hb : AEStronglyMeasurable b μ)
    (hB : ∀ᵐ z ∂μ, ‖b z‖ ≤ B) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := by
  let m (u : Lp ℝ p μ) (z : Z) := b z * u z
  have hm (u : Lp ℝ p μ) : MemLp (m u) p μ := bounded_mul_memLp hb hB u
  let L : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p μ :=
    { toFun u := (hm u).toLp (m u)
      map_add' u v := by
        rw [← MemLp.toLp_add (hm u) (hm v)]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add u v] with z hz
        change b z * (u+v) z = b z * u z + b z * v z
        rw [hz, Pi.add_apply, mul_add]
      map_smul' t u := by
        change _ = t • _
        rw [← MemLp.toLp_const_smul t (hm u)]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul t u] with z hz
        change b z * (t • u) z = t • (b z * u z)
        rw [hz, Pi.smul_apply, mul_smul_comm] }
  refine L.mkContinuous B fun u => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(hm u).coeFn_toLp, hB] with z hz hz'
  change L u z = b z * u z at hz
  rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_right hz' (norm_nonneg _)

/-- The multiplier is the pointwise product almost everywhere. -/
theorem boundedRealLpMultiplier_ae (hb : AEStronglyMeasurable b μ)
    (hB : ∀ᵐ z ∂μ, ‖b z‖ ≤ B) (u : Lp ℝ p μ) :
    boundedRealLpMultiplier hb hB u =ᵐ[μ] fun z => b z * u z := by
  exact (bounded_mul_memLp hb hB u).coeFn_toLp

/-- The stated essential bound controls the multiplier norm. -/
theorem norm_boundedRealLpMultiplier_le (hb : AEStronglyMeasurable b μ) (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ z ∂μ, ‖b z‖ ≤ B) :
    ‖(boundedRealLpMultiplier hb hB : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB₀
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [boundedRealLpMultiplier_ae hb hB u, hB] with z hz hBz
  rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_right hBz (norm_nonneg _)

end DufetelleMath.MeasureTheory
