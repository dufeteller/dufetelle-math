/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LineProbe

/-!
# One-dimensional integration by parts on almost every parameter section
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

variable {D : Market} {P : Parameters}
open LSV.Interval (Cylinder Model Point point measurable_point)

namespace Axis
variable (i : Axis)


variable {i} {r R : ℝ} {u v : Cylinder → ℝ}
def cut (i : Axis) (r R : ℝ) (u : Cylinder → ℝ) (z : Cylinder) :=
  (Icc (i.left r R) R).indicator (fun x => u (i.sweep (z.1,x))) z.2

theorem tensor_integral (hr : 0 < r)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (f : ℝ → ℝ)
    (hf : tsupport f ⊆ Ioo (i.left r R) R)
    (hi : Integrable (fun z => u z * i.tensor s f z) (D.model P).cylinder) :
    IntegrableOn (fun b => ∫ x, i.cut r R u (b,x)*f x) s (i.outer D P) ∧
    (∫ z, u z * i.tensor s f z ∂(D.model P).cylinder) =
      ∫ b in s, ∫ x, i.cut r R u (b,x)*f x ∂volume ∂i.outer D P := by
  let J := Icc (i.left r R) R
  let g (z : Cylinder) := u (i.sweep z)*f z.2
  have he : (fun z => u z*i.tensor s f z) ∘ i.sweep = (s ×ˢ J).indicator g := by
    funext z
    by_cases hz : z.2 ∈ J
    · by_cases hb : z.1 ∈ s <;> simp [g,indicator,hz,hb]
    have hn : f z.2 = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hz (Ioo_subset_Icc_self (hf h)))
    simp [g,indicator,hz,hn]
  have hm := hs.prod (measurableSet_Icc (a := i.left r R) (b := R))
  have hp := i.preserve D P
  have hl := hp.integrable_comp_of_integrable hi
  rw [he,integrable_indicator_iff hm,IntegrableOn,← Measure.prod_restrict,
    show i.inner.restrict J = volume.restrict J from i.inner_eq hr] at hl
  have hline (b : ℝ × ℝ) : (∫ x, i.cut r R u (b,x)*f x) = ∫ x in J, g (b,x) := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ J <;> simp [cut,g,indicator,J] at hx ⊢
  simp_rw [hline]
  refine ⟨hl.integral_prod_left,?_⟩
  rw [← hp.integral_comp']
  change (∫ z, ((fun z => u z*i.tensor s f z) ∘ i.sweep) z ∂_) = _
  rw [he,integral_indicator hm,← Measure.prod_restrict,
    show i.inner.restrict J = volume.restrict J from i.inner_eq hr,integral_prod g hl]

theorem Weak.fixed_test (h : i.Weak D P u v) (hr : 0 < r) (ht : r ≤ D.T) (hR : r ≤ R)
    (φ : scalarCompactTests) (hf : tsupport (φ : ℝ → ℝ) ⊆ Ioo (i.left r R) R) :
    ∀ᵐ b ∂(i.outer D P).restrict (i.panel D r R),
      (∫ x, i.cut r R v (b,x)*φ x) = -(∫ x, i.cut r R u (b,x)*deriv (φ : ℝ → ℝ) x) := by
  let J := i.panel D r R
  have hm := i.panel_measurable D r R
  have aux {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ J) :=
    h.identity (i.probe hr ht hR hs hsub φ hf)
  obtain ⟨hi,hj,_⟩ := aux hm Subset.rfl
  have hx := (tensor_integral hr hm _ hf hi).1
  have hy := (tensor_integral hr hm _ (tsupport_deriv_subset.trans hf) hj).1
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hx hy.neg ?_
  intro s hs _
  rw [Measure.restrict_restrict hs,integral_neg]
  obtain ⟨hu,hv,he⟩ := aux (hs.inter hm) inter_subset_right
  exact (tensor_integral hr (hs.inter hm) _ hf hu).2.symm.trans
    (he.trans (congrArg Neg.neg
      (tensor_integral hr (hs.inter hm) _ (tsupport_deriv_subset.trans hf) hv).2))

end Axis

end
end LSV.Calibration.CIR
