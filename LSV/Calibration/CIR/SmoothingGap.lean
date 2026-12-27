/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Smoothing

/-!
# Mollification controlled by an average of spatial translation distances
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


open ContinuousLinearMap
open scoped Convolution
local instance : (volume : Measure (ℝ×ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)


theorem smoothing_gap (p : ℝ × ℝ → ℝ) (hp : Integrable p volume) (n : ℕ) :
    (∫ z, |lsvMollify n p z-p z|) ≤
      ∫ y, lsvKernel n y*(∫ z, |p (z+ -y)-p z|) := by
  let K:=lsvKernel n
  have hK : Integrable K volume:=lsvKernel_integrable n
  have hK0 (z : ℝ×ℝ) : 0≤K z:=lsvKernel_nonneg n z
  have hKm : (∫ z,K z ∂volume)=1:=lsvKernel_mass n
  have hconv : Integrable (fun w : (ℝ×ℝ)×(ℝ×ℝ)=>K w.2*p (w.1-w.2)) (volume.prod volume) := by
    simpa only [ContinuousLinearMap.lsmul_apply,smul_eq_mul] using
      hK.convolution_integrand (lsmul ℝ ℝ) hp
  have hconst : Integrable (fun w : (ℝ×ℝ)×(ℝ×ℝ)=>K w.2*p w.1) (volume.prod volume) := by
    simpa only [mul_comm] using hp.mul_prod hK
  have hi : Integrable (fun w : (ℝ×ℝ)×(ℝ×ℝ)=>K w.2*|p (w.1-w.2)-p w.1|)
      (volume.prod volume) := by
    apply (hconv.sub hconst).abs.congr
    exact ae_of_all _ (fun w=>by
      change |K w.2*p (w.1-w.2)-K w.2*p w.1|=K w.2*|p (w.1-w.2)-p w.1|
      rw [←mul_sub,abs_mul,abs_of_nonneg (hK0 _)])
  have hmean (z : ℝ×ℝ) : lsvMollify n p z-p z=∫ y,K y*(p (z-y)-p z) ∂volume := by
    have hc : Integrable (fun y=>K y*p (z-y)) volume:=
      (lsvKernel_compact n).convolutionExists_left (lsmul ℝ ℝ)
        (lsvKernel_smooth n).continuous hp.locallyIntegrable z
    simp_rw [mul_sub]
    rw [integral_sub hc (hK.mul_const (p z)),integral_mul_const,hKm,one_mul]
    rfl
  have hpoint (z : ℝ×ℝ) : |lsvMollify n p z-p z|≤∫ y,K y*|p (z-y)-p z| ∂volume := by
    rw [hmean]
    have hh:=norm_integral_le_integral_norm (fun y=>K y*(p (z-y)-p z)) (μ:=volume)
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hK0 _)] using hh
  have hleft:=((lsvMollify_integrable n p hp).sub hp).abs
  have hb:=integral_mono hleft hi.integral_prod_left hpoint
  rw [integral_integral_swap hi] at hb
  refine hb.trans_eq ?_
  simp only [← sub_eq_add_neg,integral_const_mul,K]

end
end LSV.Calibration.CIR
