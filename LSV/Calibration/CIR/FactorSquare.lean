/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorRemainder
import LSV.NonnegativeFatouMovingBound

/-!
# Second moments from the second finite difference of the Laplace transform
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open HestonPreparation
namespace Transition
variable {ν c d r s y b a : ℝ} {μ η : Measure ℝ}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (H : Transition ν c d μ η)


def squareProbe (s y : ℝ) := ((1-exp (-(y*s)))/s)^2

theorem squareProbe_limit (y : ℝ) : Tendsto (fun s => squareProbe s y) (𝓝[>] 0) (𝓝 (y^2)) := by
  have hd : HasDerivAt (fun s => exp (-(y*s))) (-y) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul y).neg.exp)
  have he := hasDerivAt_iff_tendsto_slope.mp (hd.const_sub 1)
  have hu := (he.mono_left (nhdsGT_le_nhdsNE (a := (0:ℝ)))).pow 2
  simpa [slope_def_field,squareProbe] using hu

omit [IsProbabilityMeasure μ] in
include H in
theorem probe_integrable (hs : 0 < s) : Integrable (squareProbe s) η := by
  refine (integrable_const ((1/s)^2)).mono' (by unfold squareProbe;fun_prop) ?_
  filter_upwards [H.nonnegative] with y hy
  have hu : exp (-(y*s)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hy hs.le))
  rw [squareProbe,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hu) hs.le)
    (div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) hs.le) 2

include H in
theorem probe_equation (hs : 0 < s) :
    (∫ y, squareProbe s y ∂η) =
      (∫ y, 1-2*laplaceKernel c (y*d) ν s+laplaceKernel c (y*d) ν (2*s) ∂μ) / s^2 := by
  have he (y : ℝ) :
      squareProbe s y = (1-2*exp (-(y*s))+exp (-(y*(2*s))))/s^2 := by
    rw [squareProbe,div_pow,sub_sq,show -(y*(2*s)) = -(y*s)+ -(y*s) by ring,exp_add]
    ring
  have h₂ := mul_pos two_pos hs
  simp_rw [he]
  have hi := integrable_exp H.nonnegative hs.le
  have hj := integrable_exp H.nonnegative h₂.le
  have hk := H.kernel_integrable hs
  have hl := H.kernel_integrable h₂
  erw [integral_div,integral_add ((integrable_const (1:ℝ)).sub (hi.const_mul 2)) hj,
    integral_sub (integrable_const (1:ℝ)) (hi.const_mul 2),integral_const_mul,
    integral_add ((integrable_const (1:ℝ)).sub (hk.const_mul 2)) hl,
    integral_sub (integrable_const (1:ℝ)) (hk.const_mul 2),integral_const_mul,
    ← H.transform _ hs,← H.transform _ h₂]
  simp only [laplace,integral_const,probReal_univ,one_smul]

include H in
theorem square_bound {C : ℝ} (hc : c ≤ C) (hd : d ≤ 1)
    (hi : Integrable (fun y => y^2) μ) (hs : 0 < s) :
    (∫ y, squareProbe s y ∂η) ≤ ∫ y, 8*((C+ν*C)^2+y^2) ∂μ := by
  have hi' := (((integrable_const (1:ℝ)).sub ((H.kernel_integrable hs).const_mul 2)).add
    (H.kernel_integrable (mul_pos two_pos hs))).div_const (s^2)
  rw [H.probe_equation hs,← integral_div]
  refine integral_mono_ae hi' (((integrable_const ((C+ν*C)^2)).add hi).const_mul 8) ?_
  filter_upwards [H.start] with y hy
  have hp := H.shape
  have hc' := H.scale
  have hd' := H.decay
  have hu := kernel_difference hc' (mul_nonneg hy hd'.le) hp hs
  have hv := add_le_add hc (add_le_add (mul_le_mul_of_nonneg_left hc hp.le)
    (mul_le_of_le_one_right hy hd))
  have hl := pow_le_pow_left₀ (by positivity) hv 2
  rw [div_le_iff₀ (sq_pos_of_pos hs),mul_comm _ (s^2)]
  exact hu.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (C+ν*C-y)]) (sq_nonneg _))

include H in
theorem second {C : ℝ} (hc : c ≤ C) (hd : d ≤ 1) (hi : Integrable (fun y => y^2) μ) :
    Integrable (fun y => y^2) η ∧
    (∫ y, y^2 ∂η) ≤ ∫ y, 8*((C+ν*C)^2+y^2) ∂μ := by
  let f (n : ℕ) := 1/((n:ℝ)+1)
  have hp (n) : 0 < f n := by unfold f;positivity
  have ht : Tendsto f atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hp⟩
  exact LSV.nonnegative_fatou_bound (fun n => squareProbe (f n)) _ _
    (fun n => H.probe_integrable (hp n)) (by fun_prop)
    (fun _ => ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => sq_nonneg _)
    (fun n => H.square_bound hc hd hi (hp n))
    (ae_of_all _ fun y => (squareProbe_limit y).comp ht)

end Transition
end
end LSV.Calibration.CIR
