/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveIdentity

/-!
# The integrated price equation for compactly supported perturbations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

namespace Frequency
variable (F : Frequency)


theorem restrict (hf : Inside f) (t : ℝ) (k : ℝ → ℝ) :
    (∫ x, f (t,x)*k x) = ∫ x in Icc (-2:ℝ) 2, f (t,x)*k x := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [hf t x (lt_of_not_ge (mt abs_le.mp hx)),zero_mul]

theorem pairing (hf : Inside f) (hc : Continuous f) {k : ℝ → ℝ} (hk : Continuous k) :
    Continuous (fun t => ∫ x, f (t,x)*k x) := by
  simp_rw [restrict hf _ k]
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  exact hc.mul (hk.comp continuous_snd)

def op (k : ℝ → ℝ) (x : ℝ) := deriv (deriv k) x-deriv k x

theorem op_cont {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) : Continuous (op k) :=
  let hc := (contDiff_infty_iff_deriv.mp hk).2
  (contDiff_infty_iff_deriv.mp hc).2.continuous.sub hc.continuous

theorem op_compact {k : ℝ → ℝ} (hk : HasCompactSupport k) : HasCompactSupport (op k) :=
  hk.deriv.deriv.sub hk.deriv

theorem test (ht : 0 ≤ t) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
    (∫ x, F.mass (t,x)*k x) =
      ∫ v in 0..t, ∫ x, F.velocity (v,x)*op k x := by
  rw [F.mass_test t hk,intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc]
  simp_rw [restrict F.velocity_inside _ (op k)]
  let E := Icc (0:ℝ) t ×ˢ Icc (-2:ℝ) 2
  have hc : Continuous (fun z : Pt => F.velocity z*op k z.2) :=
    F.velocity_cont.mul ((op_cont hk).comp continuous_snd)
  have he : IntegrableOn (fun z : Pt => F.velocity z*op k z.2) E (volume.prod volume) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold E IntegrableOn at he
  rw [← Measure.prod_restrict] at he
  erw [integral_integral_swap (f := fun v x => F.velocity (v,x)*op k x) he]
  have hi : Inside F.seed := by intro v x hx; simp [seed,(vanish hx).1]
  change (∫ x, F.seed (t,x)*op k x) = _
  rw [restrict hi t (op k)]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  rw [integral_mul_const,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
    F.primitive]

end Frequency

end Wave
end
end LSV.Calibration.CIR
