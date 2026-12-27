/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RootPairing
import LSV.DensityRootWeakGradientLimit

/-!
# Interior tests with one classical partial derivative, on the full price line or factor ray
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


open LSV.Interval (Cylinder Model)

def Market.box (D : Market) (r R : ℝ) : Set Cylinder :=
  (Icc r D.T ×ˢ Icc (-R) R) ×ˢ Icc r R

theorem Market.box_compact (D : Market) (r R : ℝ) : IsCompact (D.box r R) :=
  (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

def Axis.Derivative (i : Axis) (D : Market) (u v : Cylinder → ℝ) : Prop :=
  ∀ t : D.Time, ∀ x : ℝ, ∀ y > 0, match i with
  | .price => HasDerivAt (fun z => u ((t,z),y)) (v ((t,x),y)) x
  | .factor => HasDerivAt (fun z => u ((t,x),z)) (v ((t,x),y)) y

structure Interior (D : Market) (f : Cylinder → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ C : ℝ, ∀ z, |f z| ≤ C
  support : ∃ r R, 0 < r ∧ r ≤ D.T ∧ r ≤ R ∧ Function.support f ⊆ D.box r R

structure Probe (D : Market) (i : Axis) where
  f : Cylinder → ℝ
  df : Cylinder → ℝ
  left : Interior D f
  right : Interior D df
  derivative : i.Derivative D f df

namespace Interior
variable {D : Market} {f : Cylinder → ℝ} (hf : Interior D f)

include hf

theorem square_div (P : Parameters) {a : Cylinder → ℝ} (hm : Measurable a)
    (hc : ∀ r R, 0 < r → ContinuousOn a (D.box r R))
    (hp : ∀ t : D.Time, ∀ x : ℝ, ∀ y > 0, 0 < a ((t,x),y)) :
    MemLp (fun z => f z/√(a z)) 2 (D.model P).cylinder := by
  obtain ⟨r,R,hr,ht,hR,hs⟩ := hf.support
  have hk := D.box_compact r R
  have hn : (D.box r R).Nonempty :=
    ⟨((r,R),r),⟨⟨le_rfl,ht⟩,⟨by linarith,le_rfl⟩⟩,le_rfl,hR⟩
  obtain ⟨z,hz,hb⟩ := hk.exists_isMinOn hn (hc r R hr)
  have ha : 0 < a z := hp ⟨_,hr.trans_le hz.1.1.1,hz.1.1.2⟩ _ _ (hr.trans_le hz.2.1)
  have hfin : (D.model P).cylinder (D.box r R) < ∞ := by
    unfold Model.cylinder Model.base Model.factor
    rw [Measure.prod_restrict]
    exact lt_of_le_of_lt (Measure.restrict_le_self _) hk.measure_lt_top
  obtain ⟨C,hC⟩ := hf.bounded
  refine memLp_of_bounded_finite_support _ _ hk.measurableSet hfin _
    (hf.measurable.div hm.sqrt) (|C|/√(a z)) (fun w => ?_) ?_
  · by_cases hw : w ∈ D.box r R
    · rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
      exact (div_le_div_of_nonneg_right ((hC w).trans (le_abs_self _)) (sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) (sqrt_pos_of_pos ha) (sqrt_le_sqrt (hb hw)))
    rw [Function.support_subset_iff'.mp hs w hw,zero_div,abs_zero]
    positivity
  · exact Function.support_subset_iff'.mpr fun w hw => by
      rw [Function.support_subset_iff'.mp hs w hw,zero_div]

end Interior

end
end LSV.Calibration.CIR
