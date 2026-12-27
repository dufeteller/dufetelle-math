/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Quantitative inequalities for clipping and convergence of Heston–LSV fluxes. -/
set_option autoImplicit false
namespace LSV.HestonPreparation
noncomputable section

-- D1: square-root clipping loss can be paid by the variance tail.
theorem sqrt_difference_square_le (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (h : b≤a) :
    (Real.sqrt a-Real.sqrt b)^2≤a-b := by
  have hs := Real.sqrt_le_sqrt h
  have ha2 := Real.sq_sqrt ha
  have hb2 := Real.sq_sqrt hb
  have hm := mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr hs)
  nlinarith only [ha2,hb2,hm]

theorem clipped_sqrt_loss (a R : ℝ) (ha : 0≤a) (hR : 0≤R) :
    (Real.sqrt a-Real.sqrt (min a R))^2≤max (a-R) 0 := by
  have h := sqrt_difference_square_le a (min a R) ha (le_min ha hR) (min_le_left _ _)
  by_cases hAR : a≤R
  · rw [min_eq_left hAR,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact le_max_right _ _
  · exact h.trans (by rw [min_eq_right (le_of_not_ge hAR)]; exact le_max_left _ _)

-- D1: exact Markov tail exponent, for s>1 and clipping threshold R>0.
theorem first_power_tail (a R s : ℝ) (hR : 0<R) (ha : R≤a) (hs : 1<s) :
    a ≤ R^(1-s)*a^s := by
  have ha0 : 0<a := hR.trans_le ha
  have hpow := Real.rpow_le_rpow_of_nonpos hR ha (show 1-s≤0 by linarith)
  have hm := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ha0.le s)
  rw [←Real.rpow_add ha0,show 1-s+s=(1:ℝ) by ring,Real.rpow_one] at hm
  exact hm

-- D4: factor diffusion defect in square-root coefficients.
theorem physical_sqrt_defect (ξ ε y : ℝ) (hy : 0<y) (he : 0<ε) :
    (Real.sqrt (ξ^2*y)-Real.sqrt (ξ^2*y^2/(y+ε)))^2 ≤ ξ^2*ε := by
  have hden := add_pos hy he
  have hB : ξ^2*y^2/(y+ε)≤ξ^2*y := by
    apply (div_le_iff₀ hden).2
    nlinarith only [mul_nonneg (sq_nonneg ξ) (mul_nonneg hy.le he.le)]
  have hdef : ξ^2*y-ξ^2*y^2/(y+ε)≤ξ^2*ε := by
    have hh : ξ^2*y-ξ^2*y^2/(y+ε)=ξ^2*ε*y/(y+ε) := by
      field_simp [hden.ne'] <;> ring
    rw [hh]
    apply (div_le_iff₀ hden).2
    nlinarith only [mul_nonneg (sq_nonneg ξ) (sq_nonneg ε)]
  exact (sqrt_difference_square_le _ _ (by positivity) (by positivity) hB).trans hdef

-- E2: exact pointwise generator observation bridge, with no division by P_n.
theorem weighted_observation_error (fn f g pn p : ℝ) (hpn : 0≤pn) (hp : 0≤p) :
    |fn-g| * pn ≤ |fn*pn-f*p| + |f-g| * p + |g| * |pn-p| := by
  have h1 := abs_add_le (fn*pn-f*p) (f*p-g*p)
  have h2 := abs_add_le ((fn*pn-f*p)+(f*p-g*p)) (g*p-g*pn)
  have heq : ((fn*pn-f*p)+(f*p-g*p))+(g*p-g*pn)=(fn-g)*pn := by ring
  rw [heq,abs_mul,abs_of_nonneg hpn] at h2
  have h3 : f*p-g*p=(f-g)*p := by ring
  have h4 : g*p-g*pn=g*(p-pn) := by ring
  rw [h3,abs_mul,abs_of_nonneg hp] at h1
  rw [h3,h4,abs_mul,abs_sub_comm p pn] at h2
  linarith only [h1,h2]

-- F2: the boundary estimate exponent is strictly positive in the admissible range.
theorem root_boundary_exponent (p r : ℝ) (hp : 1<p) (hr : 1<r) :
    0<p/r+1-1/r := by
  have h : 0<(p-1)/r := div_pos (by linarith) (by linarith)
  rw [sub_div] at h
  linarith

-- F2: Jacobian identity for an exponential factor, avoiding separate case splits
-- at p=0 in the positive-density algebra. Raw derivative on zero set is separate.
theorem root_jacobian_factorization (J P D r : ℝ) (hJ : 0<J) (hP : 0<P) (hr : 1<r) :
    (P/J)^(1/r-1)*(D-P)/J^2 =
      J^(-1-1/r)*P^(1/r-1)*(D-P) := by
  rw [Real.div_rpow hP.le hJ.le]
  have hJp : 0<J^(1/r-1) := Real.rpow_pos_of_pos hJ _
  have he : J^(1/r-1)*J^2=J^(1/r+1) := by
    rw [←Real.rpow_natCast J 2, ← Real.rpow_add hJ]
    congr 1 <;> push_cast <;> ring
  have hneg : J^(-1-1/r)=(J^(1/r+1))⁻¹ := by
    rw [show -1-1/r=-(1/r+1) by ring,Real.rpow_neg hJ.le]
  rw [hneg,←he]
  field_simp [hJ.ne',hJp.ne'] <;> ring

end
end LSV.HestonPreparation
