/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceVelocity

/-!
# Time-price tests and division by time away from the initial date
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)

open V5 (mesh mesh_pos mesh_limit weighted weighted_bdd weighted_dx weighted_eq)

variable (φ : scalarCompactTests) {θ : ℝ → ℝ} (hc : ContDiff ℝ ∞ θ)
  (hk : HasCompactSupport θ) (hs : tsupport θ ⊆ Ioo 0 d.T)


def tensor (φ : scalarCompactTests) (θ : ℝ → ℝ) (z : ℝ × ℝ) := θ z.1 * φ z.2

theorem tensor_bdd {u : ℝ → ℝ} (hu : Continuous u) (hv : HasCompactSupport u) :
    Bdd (tensor φ u) := by
  obtain ⟨A,hA⟩ := hv.exists_bound_of_continuous hu
  obtain ⟨B,hB⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have ha := (norm_nonneg _).trans (hA 0)
  have hb := (norm_nonneg _).trans (hB 0)
  refine ⟨(hu.measurable.comp measurable_fst).mul
    (φ.property.1.continuous.measurable.comp measurable_snd),A*B,by positivity,fun z => ?_⟩
  rw [tensor,← Real.norm_eq_abs,norm_mul]
  exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ha

theorem tensor_integrable {u : ℝ → ℝ} (hu : Continuous u) (hv : HasCompactSupport u) :
    Integrable (tensor φ u) (plane T) := by
  have hi : Integrable u := hu.integrable_of_hasCompactSupport hv
  have hj : Integrable φ.val := φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2
  exact (show Integrable u (times T) from hi.integrableOn).mul_prod hj

def divide (θ : ℝ → ℝ) (t : ℝ) := θ t / t

include hc hs in
theorem divide_continuous : Continuous (divide θ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · have hh : t ∉ tsupport θ := by intro h; exact (hs h).1.ne ht.symm
    refine continuousAt_const.congr_of_eventuallyEq (f := fun _ => (0:ℝ)) ?_
    filter_upwards [isClosed_tsupport θ |>.isOpen_compl.mem_nhds hh] with y hy
    exact (congrArg (· / y) (image_eq_zero_of_notMem_tsupport hy)).trans (zero_div y)
  exact hc.continuous.continuousAt.div continuousAt_id ht

include hk in
theorem divide_compact : HasCompactSupport (divide θ) := by
  unfold divide
  simp only [div_eq_mul_inv]
  exact hk.mul_right

include hc hk hs in
theorem test_square : MemLp (tensor φ (divide θ)) 2 (plane d.T) := by
  have hu := divide_continuous hc hs
  have hv := divide_compact hk
  have hb := tensor_bdd φ hu hv
  have hi := tensor_integrable (T := d.T) φ hu hv
  rw [memLp_two_iff_integrable_sq hb.meas.aestronglyMeasurable]
  simpa only [sq] using bounded_product hb hi

theorem tensor_time {z : ℝ × ℝ} (hz : z.1 ∈ Ioc 0 T) :
    z.1 * tensor φ (divide θ) z = tensor φ θ z := by
  rw [tensor,divide,← mul_assoc,mul_div_cancel₀ _ hz.1.ne',tensor]

end Fisher

end
end LSV.Calibration.CIR
