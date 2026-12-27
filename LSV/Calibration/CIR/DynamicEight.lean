/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicAnchor

/-!
# The two local integrability requirements of the homogeneous chain rule
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}


theorem window_energy (H : Interior D c d) (hk : 0 < K) (hw : Integrable U.burden U.law) :
    ∀ᵐ t ∂spanTime c d, Chain.Energy K (row (U.ratioRep n) t)
      (row U.weightRep t) (row (U.anchor n K) t) := by
  filter_upwards [ae_mono H.times (U.sections n hw),(U.anchor_int n H hk).prod_right_ae,
    Measure.ae_ae_of_ae_prod (U.local_ae H (U.anchor_bound n))] with t ht hi he
  refine Chain.log_energy ht.w ht.b ht.weight_le (fun x => (ht.bounds x).2)
    (fun x => U.anchor_nonneg n K (t,x)) hi ?_
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem
    (show MeasurableSet (Chain.box (K+2)) from measurableSet_Icc)] with x hx hx'
  simp only [row,anchor,indicator_of_mem hx']
  exact hx

theorem flow_square : ∀ᵐ z ∂U.law,
    U.flow n z^2 ≤ (fluxCost P D.H.hi*cap P n)^2*(U.biased 0 z * U.total z) := by
  filter_upwards [U.flow_total n,U.paid_values] with z h hz
  have ha := mul_nonneg (U.biased_pos 0 hz).le (zero_le_one.trans (U.total_bounds hz).1)
  have he := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show U.ratio n z ≤ cap P n from (U.ratio_bounds n hz).2)
      (fluxCost_pos P D.H.hi).le) (sqrt_nonneg _))
  simpa only [sq_abs,mul_pow,sq_sqrt ha] using pow_le_pow_left₀ (abs_nonneg _) he 2

theorem estimate_eight (H : Interior D c d) (hk : 0 < K) (hw : Integrable U.burden U.law) :
    Integrable (fun z => U.densityFlow n z^2/U.weightRep z) ((spanTime c d).prod (line K)) := by
  obtain ⟨l,b,hl,_,hq⟩ := Interior.prices U H hk
  have hl' : (spanTime c d).prod (line K) ≤ area c d :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have ht := (U.local_integral H U.total_meas (U.total_int hw)).mono_measure hl'
  let A := (fluxCost P D.H.hi*cap P n)^2
  refine (ht.const_mul (A*b)).mono'
    ((((U.terms n H hw).fm.pow_const 2).div U.weightRep_meas).aestronglyMeasurable) ?_
  filter_upwards [hq,ae_mono hl' (U.local_ae H U.paid_values),
    ae_mono hl' (U.local_ae H (U.flow_square n)),
    ae_mono (hl'.trans H.plane) (U.weight_eq hw)] with z hz hv hs he
  have hp := hl.trans_le hz.1
  have hh := U.biased_pos 0 hv
  have hu := zero_lt_one.trans_le (U.total_bounds hv).1
  rw [he,Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hh.le),div_le_iff₀ hh,
    densityFlow,mul_pow]
  calc
    _ ≤ U.F.q.q z^2 * (A*(U.biased 0 z * U.total z)) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = U.F.q.q z*(A*(U.F.q.q z*U.total z)*U.biased 0 z) := by ring
    _ ≤ b*(A*(U.F.q.q z*U.total z)*U.biased 0 z) :=
      mul_le_mul_of_nonneg_right hz.2 (by unfold A; positivity)
    _ = _ := by ring

theorem chain_budget (j : ℕ) (H : Interior D c d) (hk : 0 < K) (hw : Integrable U.burden U.law) :
    Chain.Budget c d K (U.ratioRep n) U.weightRep (U.anchor n K) (U.densityFlow j) :=
  ⟨U.window_energy n H hk hw,U.anchor_int n H hk,U.estimate_eight j H hk hw⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
