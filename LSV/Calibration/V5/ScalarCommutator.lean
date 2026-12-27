/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarFlux

/-!
# A uniform local bound for the commutator with Lipschitz diffusion
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open scoped ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

open Parabolic

variable {a : Field} {T δ : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}


structure SliceLaw (μ : ProbabilityMeasure ℝ) (q : ℝ → ℝ) : Prop where
  meas : Measurable q
  pos : ∀ x, 0 < q x
  law : volume.withDensity (fun y => ENNReal.ofReal (q y)) = (μ : Measure ℝ)

variable {q : ℝ → ℝ} {μ : ProbabilityMeasure ℝ} {B t x : ℝ}

theorem SliceLaw.integral (hq : SliceLaw μ q) (f : ℝ → ℝ) :
    (∫ y, f y ∂(μ : Measure ℝ)) = ∫ y, q y * f y := by
  rw [← hq.law,integral_withDensity_ofReal _ _ hq.meas.aemeasurable
    (ae_of_all _ (fun y => (hq.pos y).le))]

theorem SliceLaw.local_pair (hq : SliceLaw μ q) (hB : 0 < B)
    (hb : ∀ y, |x-y| ≤ δ → q y ≤ B)
    {f k : ℝ → ℝ} (hi : Integrable k)
    (h : ∀ y, |f y| ≤ k (x-y)) (hz : ∀ y, δ < |x-y| → f y = 0) :
    |∫ y, f y ∂(μ : Measure ℝ)| ≤ B * ∫ y, k y := by
  rw [hq.integral,← integral_sub_left_eq_self k volume x,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hi.comp_sub_left x).const_mul _) (ae_of_all _ fun y => ?_)
  rw [norm_mul,Real.norm_of_nonneg (hq.pos y).le,Real.norm_eq_abs]
  rcases le_or_gt |x-y| δ with hh|hh
  · exact mul_le_mul (hb y hh) (h y) (abs_nonneg _) hB.le
  rw [hz y hh,abs_zero,mul_zero]
  exact mul_nonneg hB.le ((abs_nonneg _).trans (h y))

theorem density_bound (Q : ℝ → ProbabilityMeasure ℝ) (hδ : 0 < δ)
    (hq : SliceLaw (Q t) q) (hB : 0 < B) (hb : ∀ y, |x-y| ≤ δ → q y ≤ B) :
    |density Q δ (t,x)| ≤ B := by
  simp only [density,averageLaw,scalarMeasureConvolution,mul_one]
  simpa only [scalarScaledBump_mass δ hδ,mul_one] using hq.local_pair hB hb
    (f := fun y => scalarScaledBump δ (x-y))
    (scalarScaledBump_integrable δ hδ)
    (fun y => (abs_of_nonneg (scalarScaledBump_nonnegative δ hδ (x-y))).le)
    (fun y h => scalarScaledBump_zero δ hδ _ h.le)

def Elliptic.fee (H : Elliptic a T) :=
  ((H.K : ℝ)*scalarBumpDerivativeMoment + H.hi)/2

theorem commutator (H : Elliptic a T) (ht : t ∈ Icc 0 T) (hδ : 0 < δ)
    (hq : SliceLaw (Q t) q) (hB : 0 < B) (hb : ∀ y, |x-y| ≤ δ → q y ≤ B) :
    |weighted Q H.coeff (scalarScaledBump δ) (t,x) - a (t,x)/2*slope Q δ (t,x)| ≤ B * H.fee := by
  let k := scalarScaledBump δ
  have hc := scalarScaledBump_smooth δ
  have hk := bump_compact hδ
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hu : 0 < H.hi := H.positive.trans_le ((H.bounds _ ht x).1.trans (H.bounds _ ht x).2)
  have ha (y : ℝ) : |a (t,y)| ≤ H.hi := by
    rw [abs_of_pos (H.positive.trans_le (H.bounds t ht y).1)]
    exact (H.bounds _ ht y).2
  let f (y : ℝ) := (deriv k (x-y)*a (t,y)+k (x-y)*a (t,y))/2 -
    a (t,x)/2*(deriv k (x-y)*1)
  have hm : Measurable (fun y => a (t,y)) := H.measurable.comp (measurable_const.prodMk measurable_id)
  have he : weighted Q H.coeff k (t,x) - a (t,x)/2*slope Q δ (t,x) =
      ∫ y, f y ∂(Q t : Measure ℝ) := by
    have h₁ := scalarMeasureConvolution_slice_integrable (Q t) k _ hc.continuous hk hm H.hi ha x
    have h₂ := scalarMeasureConvolution_slice_integrable (Q t) (deriv k) _ hd.continuous hk.deriv hm H.hi ha x
    have h₃ := scalarMeasureConvolution_slice_integrable (Q t) (deriv k) (fun _ => 1)
      hd.continuous hk.deriv measurable_const 1 (by simp) x
    unfold weighted slope averageLaw scalarMeasureConvolution f
    simp only [H.coeff_eq ht]
    rw [integral_sub ((h₂.fun_add h₁).div_const _) (h₃.const_mul _),integral_div,
      integral_add h₂ h₁,integral_const_mul]
  let J (u : ℝ) := ((H.K:ℝ)*(|u| *|deriv k u|) + H.hi*k u)/2
  obtain ⟨h₁,h₂⟩ := scalarScaledBump_derivative_moment δ hδ
  have h₃ := h₁.const_mul (H.K:ℝ)
  have h₄ := (scalarScaledBump_integrable δ hδ).const_mul H.hi
  have hj : Integrable J := (h₃.fun_add h₄).div_const _
  have hv : (∫ u, J u) = H.fee := by
    unfold J k
    rw [integral_div,integral_add h₃ h₄,integral_const_mul,integral_const_mul,h₂,
      scalarScaledBump_mass δ hδ,mul_one]
    rfl
  change |weighted Q H.coeff k (t,x) - _| ≤ _
  rw [he,← hv]
  refine hq.local_pair hB hb hj ?_ ?_
  · intro y
    have hl := (H.lip t ht).dist_le_mul y x
    rw [Real.dist_eq,Real.dist_eq,abs_sub_comm y x] at hl
    have h₅ := mul_le_mul_of_nonneg_left hl (abs_nonneg (deriv k (x-y)))
    have h₆ := mul_le_mul_of_nonneg_left (ha y) (scalarScaledBump_nonnegative δ hδ (x-y))
    rw [show f y = (deriv k (x-y)*(a (t,y)-a (t,x))+k (x-y)*a (t,y))/2 by unfold f; ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ k (x-y) from scalarScaledBump_nonnegative δ hδ _)]
    unfold k at *
    linarith only [h₅,h₆]
  intro y hy
  have hz : x-y ∉ tsupport k := fun h => hy.not_ge (abs_le.mpr (bump_support hδ h))
  have hk' : k (x-y) = 0 := image_eq_zero_of_notMem_tsupport hz
  have hd' : deriv k (x-y) = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_deriv_subset h)
  simp [f,hk',hd']

end
end LSV.Calibration.V5
