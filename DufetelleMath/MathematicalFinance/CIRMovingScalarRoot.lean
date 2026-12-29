/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingScalarAlgebra
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Take square roots under a uniform ellipticity lower bound, including the last Lipschitz price derivative. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι Θ : Type*} [MetricSpace Θ] {n : ℕ} {f g : ι → Θ → ℝ → ℝ}
local notation "Dx[" u "]" => fun (i : ι) (t : Θ) => deriv ((u) i t)

private theorem hasDerivAt_invRoot {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z : ℝ => (Real.sqrt z)⁻¹) ((-1/2) * (Real.sqrt x)⁻¹ ^ 3) x := by
  have he := ((hasDerivAt_id' x).sqrt hx.ne').inv (Real.sqrt_pos.mpr hx).ne'
  convert he using 1
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

private theorem invRoot_lipschitz {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    ‖(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹‖ ≤ (Real.sqrt m)⁻¹ ^ 3 * ‖x - y‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Ici m)
    (f := fun z : ℝ => (Real.sqrt z)⁻¹)
    (fun z hz => (hasDerivAt_invRoot (hm.trans_le hz)).differentiableAt)
    ?_ (convex_Ici m) hy hx
  intro z hz
  rw [(hasDerivAt_invRoot (hm.trans_le hz)).deriv,norm_mul,Real.norm_of_nonneg
    (by positivity : 0 ≤ (Real.sqrt z)⁻¹ ^ 3)]
  refine (mul_le_of_le_one_left (by positivity) (by norm_num : ‖(-1:ℝ)/2‖ ≤ 1)).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt hz)

theorem HasCIRPriceDerivatives.invRoot_zero (hf : HasCIRPriceDerivatives 0 f)
    {m : ℝ} (hm : 0 < m) (hb : ∀ i t x, m ≤ f i t x) :
    HasCIRPriceDerivatives 0 (fun i t x => (Real.sqrt (f i t x))⁻¹) := by
  obtain ⟨A,hA,hc,_,hl⟩ := hasCIRPriceDerivatives_zero_iff.mp hf
  let c := (Real.sqrt m)⁻¹
  have hp : 0 < c := by unfold c; positivity
  refine hasCIRPriceDerivatives_zero_iff.mpr ⟨max c (c^3*A),hp.le.trans (le_max_left _ _),
    fun i x => (hc i x).sqrt.inv₀ (fun t => (Real.sqrt_pos.mpr (hm.trans_le (hb i t x))).ne'),?_,?_⟩
  · intro i t x
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ (le_max_left _ _)
    simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm)
      (Real.sqrt_le_sqrt (hb i t x))
  · intro i t x y
    refine (invRoot_lipschitz hm (hb i t x) (hb i t y)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hl i t x y) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

end DufetelleMath.MathematicalFinance
