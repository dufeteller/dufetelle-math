/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveLaw

/-!
# The perturbed curve is the actual scalar price law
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

variable {Q R : ℝ → ProbabilityMeasure ℝ} {μ ν : ProbabilityMeasure ℝ}


variable (ha : Admissible F.mass F.velocity s a)

include ha in
theorem generator (ht : t ∈ Icc (0:ℝ) 1) (hq : SliceLaw μ (fun x => base (t,x)))
    (hr : SliceLaw ν (fun x => density F.mass a (t,x))) {k : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ k) (hk : HasCompactSupport k) :
    (∫ x, coefficient F.mass F.velocity a (t,x)/2 * op k x ∂(ν : Measure ℝ)) =
      (∫ x, 1/2 * op k x ∂(μ : Measure ℝ)) + a*∫ x, F.velocity (t,x)*op k x := by
  obtain ⟨B,hB⟩ := (op_compact hk).exists_bound_of_continuous (op_cont hc)
  have hi := (probability hq).1.mul_bdd
    (continuous_const.mul (op_cont hc)).aestronglyMeasurable
    (ae_of_all _ fun x => (norm_mul ((1:ℝ)/2) (op k x)).le.trans
      (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)))
  have hj : Integrable (fun x => F.velocity (t,x)*op k x) :=
    ((F.velocity_cont.comp (continuous_const.prodMk continuous_id)).mul
      (op_cont hc)).integrable_of_hasCompactSupport (op_compact hk).mul_left
  erw [hr.integral,hq.integral,← integral_const_mul,← integral_add hi (hj.const_mul a)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [Pi.mul_apply]
  linear_combination (op k x/2)*ha.identity t ht x

include ha in
theorem equation :
    ∃ R : ℝ → ProbabilityMeasure ℝ, PriceEquation (coefficient F.mass F.velocity a) 1 R ∧
      ∀ t ∈ Icc (0:ℝ) 1, SliceLaw (R t) (fun x => density F.mass a (t,x)) := by
  obtain ⟨Q,hQ,hq⟩ := reference
  obtain ⟨R,hR,hr⟩ := F.curve ha hQ.1 hq
  refine ⟨R,⟨hR,?_⟩,hr⟩
  intro k hc hk t ht
  have hb := hk.exists_bound_of_continuous hc.continuous
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  let G (t : ℝ) := ∫ x, (1:ℝ)/2 * op k x ∂(Q t : Measure ℝ)
  let V (t : ℝ) := ∫ x, F.velocity (t,x)*op k x
  have hi : IntervalIntegrable G volume 0 t := by
    have hh := scalar_generator_pairing_integrable Q hQ.1 (fun _ => 1) measurable_const 1 1
      one_pos.le (by simp) k hc hk
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hh.mono_set (Icc_subset_Icc le_rfl ht.2)
  have hj : Continuous V := pairing F.velocity_inside F.velocity_cont (op_cont hc)
  have he : EqOn (fun v => ∫ x, coefficient F.mass F.velocity a (v,x)/2 * op k x ∂(R v : Measure ℝ))
      (fun v => G v+a*V v) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    intro v hv
    have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv.1,hv.2.trans ht.2⟩
    exact F.generator ha hv' (hq v hv') (hr v hv') hc hk
  rw [F.correction (hq t ht) (hr t ht) hc.continuous hb,
    F.correction (hq 0 h₀) (hr 0 h₀) hc.continuous hb,hQ.2 k hc hk t ht,F.test ht.1 hc]
  simp only [(F.early (show (0:ℝ) ≤ 1/2 by norm_num) _).2.1,zero_mul,integral_zero,
    mul_zero,add_zero]
  erw [intervalIntegral.integral_congr he,intervalIntegral.integral_add hi
    ((continuous_const.mul hj).intervalIntegrable 0 t),intervalIntegral.integral_const_mul]
  exact add_assoc ..

end Frequency

end Wave
end
end LSV.Calibration.CIR
