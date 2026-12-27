/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.InitialEstimate

/-!
# A vanishing starting time and exact initial moments

For each fixed finite family, the scale t² tends to zero. At an arbitrary
initial factor point, continuity on the open interval makes the quadratic
loss small. The upper bound for domination comes from a single compact
interval around the anchor and holds at every price.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

structure Start (P : Potential d) (ι : Type*) where
  test : ι → (ℝ × ℝ →ᵇ ℝ)
  L : ℝ
  hL : 0 < L
  t : ℕ → ℝ
  ht : ∀ n, t n ∈ Ioc 0 d.T
  tends : Tendsto t atTop (𝓝 0)

namespace Start
variable (S : Start P ι)

def stage (n : ℕ) : Family P ι where
  t := S.t n
  ht := Ioc_subset_Icc_self (S.ht n)
  scale := (S.t n)^2
  scale_pos := pow_pos (S.ht n).1 _
  L := S.L
  L_pos := S.hL
  test := S.test

def values (w : ℝ × ℝ) (i : ι) := S.test i w

theorem loss_local (ε : ℝ) (w : ℝ × ℝ) (hw : w.2 ∈ d.I)
    (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 w.1)) {C : ℝ} (hC : S.L * P.U (0,w.2) < C) :
    ∃ l r : ℝ, l < r ∧ Ioo l r ⊆ d.I ∧
      ∀ᶠ n in atTop, ∀ y ∈ Ioo l r, (S.stage n).loss ε (S.values w) (x n) y ≤ C := by
  let D : Set ((ℝ × ℝ) × ℝ) := (Icc 0 d.T ×ˢ univ) ×ˢ d.I
  let z : (ℝ × ℝ) × ℝ := ((0,w.1),w.2)
  let F (u : (ℝ × ℝ) × ℝ) := S.L * P.U (u.1.1,u.2) +
    ∑ i, (S.test i w - S.test i (u.1.2,u.2))^2 / (2*ε)
  have hc : ContinuousOn F D := by
    have hu := P.continuous P.U (by simp)
    have hcomp : ContinuousOn (fun u : (ℝ × ℝ) × ℝ => P.U (u.1.1,u.2)) D :=
      hu.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        (fun _ hz => ⟨hz.1.1,hz.2⟩)
    have hsum : Continuous (fun u : (ℝ × ℝ) × ℝ =>
        ∑ i, (S.test i w - S.test i (u.1.2,u.2))^2 / (2*ε)) := by
      have hh (i : ι) := (S.test i).continuous
      fun_prop
    exact (continuousOn_const.mul hcomp).add hsum.continuousOn
  have hz : z ∈ D := ⟨⟨⟨le_rfl,d.T_pos.le⟩,mem_univ _⟩,hw⟩
  have he : F z < C := by simpa [F,z] using hC
  have hmem : {u | F u < C} ∈ 𝓝[D] z := (hc z hz).preimage_mem_nhdsWithin (gt_mem_nhds he)
  obtain ⟨N,hN,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
  obtain ⟨V,hV,J,hJ,hVJ⟩ := mem_nhds_prod_iff.mp hN
  obtain ⟨l,r,hw',hs⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hJ (d.isOpen.mem_nhds hw))
  refine ⟨l,r,hw'.1.trans hw'.2,fun _ hy => (hs hy).2,?_⟩
  filter_upwards [(S.tends.prodMk_nhds hx).eventually hV] with n hn
  intro y hy
  have hD : ((S.t n, x n),y) ∈ D :=
    ⟨⟨Ioc_subset_Icc_self (S.ht n),mem_univ _⟩,(hs hy).2⟩
  have hlt : F ((S.t n,x n),y) < C := hsub ⟨hVJ ⟨hn,(hs hy).1⟩,hD⟩
  exact hlt.le

/-- Uniform in θ, even along an arbitrary sequence of diverging parameters. -/
theorem trial_eventually {ε : ℝ} (hε : 0 < ε) (w : ℝ × ℝ) (hw : w.2 ∈ d.I)
    (x : ℕ → ℝ) (hx : Tendsto x atTop (𝓝 w.1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ θ,
      (S.stage n).trial ε θ (S.values w) (x n) < S.L * P.U (0,w.2) + δ := by
  obtain ⟨l,r,hlr,hI,h⟩ := S.loss_local ε w hw x hx
    (C := S.L * P.U (0,w.2) + δ/2) (by linarith)
  have hh : Tendsto (fun n => (S.t n)^2 * log (r-l)) atTop (𝓝 0) := by
    simpa using (S.tends.pow 2).mul_const (log (r-l))
  filter_upwards [h,hh.eventually (lt_mem_nhds (by linarith : -(δ/2) < (0:ℝ)))] with n hn h'
  intro θ
  apply ((S.stage n).trial_interval hε (S.values w) θ (x n) hlr hI hn).trans_lt
  change -(δ/2) < (S.stage n).scale * log (r-l) at h'
  linarith

theorem uniform_trial {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n θ w x, (S.stage n).trial ε θ (S.values w) x ≤ C := by
  obtain ⟨l,r,_,hr,hI⟩ := exists_Icc_mem_subset_of_mem_nhds
    (d.isOpen.mem_nhds d.anchor_mem)
  have hin := mem_interior_iff_mem_nhds.mpr hr
  rw [interior_Icc] at hin
  have hk : IsCompact (Icc (0:ℝ) d.T ×ˢ Icc l r) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn
    ((P.continuous P.U (by simp)).mono (fun _ hu => ⟨hu.1,hI hu.2⟩))
  let C := S.L * K + ∑ i, (‖S.test i‖ + ‖S.test i‖)^2 / (2*ε)
  refine ⟨C + d.T^2 * |log (r-l)|,?_⟩
  intro n θ w x
  have hb (y : ℝ) (hy : y ∈ Ioo l r) : (S.stage n).loss ε (S.values w) x y ≤ C := by
    have hu : P.U (S.t n,y) ≤ K := (le_abs_self _).trans
      (hK (S.t n,y) ⟨Ioc_subset_Icc_self (S.ht n),Ioo_subset_Icc_self hy⟩)
    refine add_le_add (mul_le_mul_of_nonneg_left hu S.hL.le) (Finset.sum_le_sum fun i _ => ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add ((S.test i).norm_coe_le_norm w) ((S.test i).norm_coe_le_norm (x,y)))) _
  apply ((S.stage n).trial_interval hε (S.values w) θ x (hin.1.trans hin.2)
    (Ioo_subset_Icc_self.trans hI) hb).trans
  have hsq : (S.stage n).scale ≤ d.T^2 :=
    pow_le_pow_left₀ (S.ht n).1.le (S.ht n).2 2
  rw [sub_eq_add_neg, ← mul_neg]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (neg_le_abs _) (S.stage n).scale_pos.le |>.trans
    (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)))

end Start
end
end LSV.Interval
