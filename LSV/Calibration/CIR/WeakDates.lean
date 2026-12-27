/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceSpatial

/-!
# Lipschitz time sections from a bounded distributional derivative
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


def Temporal (T : ℝ) (a : Field) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ x ∂volume, ∃ v : ℝ → ℝ,
    SectionDerivative (Ioo 0 T) (fun t => a (t,x)) v ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), |v t| ≤ K

structure DateLine (T : ℝ) (a : Field) (K x : ℝ) (u : ℝ → ℝ) : Prop where
  agree : u =ᵐ[volume.restrict (Ioo 0 T)] fun t => a (t,x)
  lip : ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 T, |u t-u s| ≤ K*|t-s|

variable {K x y : ℝ} {u v : ℝ → ℝ}

theorem date_line (h : SectionDerivative (Ioo 0 T) (fun t => f (t,x)) v)
    (hk : ∀ᵐ t ∂volume.restrict (Ioo 0 T), |v t| ≤ K) :
    ∃ g, DateLine T f K x g := by
  obtain ⟨g,he,ha,hd⟩ := h
  refine ⟨g,he,fun s hs t ht => ?_⟩
  rw [← (ha t ht s hs).integral_deriv_eq_sub,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (hd.and hk)] with w hw
  intro h'
  have hm : w ∈ Ioo 0 T := ⟨(lt_min ht.1 hs.1).trans h'.1,
    h'.2.trans_lt (max_lt ht.2 hs.2)⟩
  exact (hw hm).1.deriv.symm ▸ (hw hm).2

theorem DateLine.cont (h : DateLine T f K x u) (hk : 0 ≤ K) : ContinuousOn u (Ioo 0 T) := by
  have hl : LipschitzOnWith ⟨K,hk⟩ u (Ioo 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    rw [Real.dist_eq,Real.dist_eq]
    exact h.lip t ht s hs
  exact hl.continuousOn

include H in
theorem DateLine.same_time (hk : 0 ≤ K) (h : DateLine d.T d.a K x u)
    (g : DateLine d.T d.a K y v) {t : ℝ} (ht : t ∈ Ioo 0 d.T) :
    |u t-v t| ≤ H.K*|x-y| := by
  let F (s : ℝ) := |u s-v s|
  let L := H.K*|x-y|
  have hc : ContinuousOn F (Ioo 0 d.T) := ((h.cont hk).sub (g.cont hk)).abs
  have he : (fun s => min (F s) L) =ᵐ[volume.restrict (Ioo 0 d.T)] F := by
    filter_upwards [h.agree,g.agree,ae_restrict_mem measurableSet_Ioo] with s hs hy hm
    exact min_eq_left (show F s ≤ L by
      unfold F L
      rw [hs,hy]
      exact H.lip s (Ioo_subset_Icc_self hm) x y)
  have hh := Measure.eqOn_open_of_ae_eq he isOpen_Ioo (hc.inf continuousOn_const) hc ht
  exact (min_eq_left_iff.mp hh)

end Fisher

end
end LSV.Calibration.CIR
