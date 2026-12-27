/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Floor
import LSV.Calibration.CIR.Moving

/-!
# Entry estimate at the closed edge by a quadratic dual penalty
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

def values (w : ℝ × ℝ) (i : ι) := boundedTest (A.test i) w

def initial (μ : ProbabilityMeasure (ℝ × ℝ)) (i : ι) :=
  ∫ w, A.values w i ∂(μ : Measure (ℝ × ℝ))

def trial (ε : ℝ) (t : Ioi (0:ℝ)) (v : ι → ℝ) (w : ℝ × ℝ) (x : ℝ) :=
  (∑ i, v i*A.values w i) - ε/2 * ∑ i, (v i)^2 - (A.slice (t,v,x)).psi

def loss (ε : ℝ) (w p : ℝ × ℝ) :=
  A.U.U p.2 + ∑ i, (A.values w i - A.values p i)^2 / (2*ε)

theorem trial_interval {ε a b : ℝ} (hε : 0 < ε) (ha : 0 < a) (hab : a < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : Ioi (0:ℝ)) (v : ι → ℝ) (w : ℝ × ℝ) (x C : ℝ),
      (∀ y ∈ Ioo a b, A.loss ε w (x,y) ≤ C) → A.trial ε t v w x ≤ C + t.val*B := by
  obtain ⟨B,hB,h⟩ := A.U.mode.interval_floor A.P.ν ha hab
  refine ⟨B,hB,fun t v w x C hC => ?_⟩
  let c := (∑ i, v i*A.values w i) - ε/2 * ∑ i, (v i)^2
  have he : c-C-t.val*B ≤ (A.slice (t,v,x)).psi := by
    refine h (A.slice (t,v,x)) rfl rfl (c-C) (fun y hy => ?_)
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Interval.square_penalty hε (A.values w i) (A.values (x,y) i) (v i))
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hh
    have hu := hC y hy
    unfold loss at hu
    change c - C ≤ (∑ i, v i*A.values (x,y) i) - A.U.U y
    unfold c
    linarith
  change c - _ ≤ _
  linarith

theorem loss_local (ε : ℝ) (w : ℝ × ℝ) (hw : 0 ≤ w.2)
    (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 w.1)) {C : ℝ} (hC : A.U.U w.2 < C) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ᶠ n in atTop, ∀ y ∈ Ioo a b, A.loss ε w (x n,y) ≤ C := by
  let D : Set (ℝ × ℝ) := univ ×ˢ Ici 0
  have hc : ContinuousOn (A.loss ε w) D := by
    have hu := A.U.continuous.comp continuous_snd.continuousOn
      (show MapsTo Prod.snd D (Ici 0) from fun _ h => h.2)
    have hsum : Continuous (fun p => ∑ i, (A.values w i - A.values p i)^2 / (2*ε)) := by
      unfold values
      fun_prop
    exact hu.add hsum.continuousOn
  have he : A.loss ε w w < C := by simpa [loss] using hC
  have hmem : {u | A.loss ε w u < C} ∈ 𝓝[D] w :=
    (hc w ⟨mem_univ _,hw⟩).preimage_mem_nhdsWithin (gt_mem_nhds he)
  obtain ⟨N,hN,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
  obtain ⟨V,hV,J,hJ,hVJ⟩ := mem_nhds_prod_iff.mp hN
  obtain ⟨l,r,hw',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hJ
  obtain ⟨a,ha,ha'⟩ := exists_between hw'.2
  refine ⟨a,r,hw.trans_lt ha,ha',?_⟩
  filter_upwards [hx.eventually hV] with n hn y hy
  have hlt : A.loss ε w (x n,y) < C := hsub ⟨hVJ ⟨hn,hs ⟨(hw'.1.trans ha).trans hy.1,hy.2⟩⟩,
    mem_univ _,(hw.trans_lt (ha.trans hy.1)).le⟩
  exact hlt.le

theorem trial_eventually {ε : ℝ} (hε : 0 < ε) {t : ℕ → Ioi (0:ℝ)}
    (ht : Tendsto (fun n => (t n).val) atTop (𝓝 0)) (w : ℝ × ℝ) (hw : 0 ≤ w.2)
    (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 w.1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ v, A.trial ε (t n) v w (x n) < A.U.U w.2 + δ := by
  obtain ⟨a,b,ha,hb,h⟩ := A.loss_local ε w hw x hx (C := A.U.U w.2 + δ/2) (by linarith)
  obtain ⟨B,_,he⟩ := A.trial_interval hε ha hb
  have hh : Tendsto (fun n => (t n).val*B) atTop (𝓝 0) := by simpa using ht.mul_const B
  filter_upwards [h,hh.eventually (gt_mem_nhds (half_pos hδ))] with n hn h' v
  exact (he (t n) v w _ _ hn).trans_lt (by linarith)

theorem uniform_trial {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ C : ℝ, ∀ t : Ioi (0:ℝ), t.val ≤ T → ∀ v w x, A.trial ε t v w x ≤ C := by
  obtain ⟨B,hB,h⟩ := A.trial_interval hε one_pos one_lt_two
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (A.U.continuous.mono (fun _ hy => one_pos.le.trans hy.1))
  let C := K + ∑ i, (A.B i + A.B i)^2 / (2*ε)
  refine ⟨C + T*B,fun t ht v w x => (h t v w x C ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht hB))⟩
  intro y hy
  refine add_le_add ((le_abs_self _).trans (hK y (Ioo_subset_Icc_self hy)))
    (Finset.sum_le_sum fun i _ => ?_)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add ((boundedTest (A.test i)).norm_coe_le_norm w)
      ((boundedTest (A.test i)).norm_coe_le_norm (x,y)))) _

end Stage
end
end LSV.Calibration.CIR
