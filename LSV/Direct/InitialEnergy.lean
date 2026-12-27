/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Origin

/-!
# Initial energy for a moving corrected moment

Convex duality reduces the moving vector to the initial one. The error
is bounded uniformly on the compact range of the moment path. The
argument works along any positive sequence tending to zero.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Direct
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]
  {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d} {ε : ℝ}

theorem compare_energy (U : Family P ι) (Q : ProbabilityMeasure ℝ)
    (hε : 0 < ε) {v w m r : ι → ℝ} (hv : corrected (U.raw Q) ε v = m)
    (hw : corrected (U.raw Q) ε w = r) {C : ℝ} (hc : ‖v‖ ≤ C) :
    U.energy Q ε v ≤ U.energy Q ε w + (Fintype.card ι : ℝ) * C * ‖m-r‖ := by
  have hs := U.potential_support Q ε w v
  have hn : 0 ≤ ε/2 * ∑ i, (v i - w i)^2 := by positivity
  rw [hw] at hs
  have hh : ∑ i, v i * (m i - r i) ≤ (Fintype.card ι : ℝ) * C * ‖m-r‖ := by
    calc
      _ ≤ ∑ _ : ι, C * ‖m-r‖ := by
        apply Finset.sum_le_sum
        intro i _
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact mul_le_mul ((norm_le_pi_norm v i).trans hc)
          (norm_le_pi_norm (m-r) i) (abs_nonneg _) ((norm_nonneg v).trans hc)
      _ = _ := by simp [mul_assoc]
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib] at hh hs
  rw [U.dual_identity,U.dual_identity,hv,hw]
  linarith

theorem entry (S : Start P ι) (Z : ScalarRealization A μ) (hμ : P.Initial μ)
    (hε : 0 < ε) {m : ℝ → ι → ℝ} (hm : Continuous m) (h₀ : m 0 = S.initial μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      let W := S.window n
      (W.family W.τ).energy (Z.Q W.τ) ε (W.invPath Z ε m W.τ) ≤
        S.L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + δ := by
  let X (t : ℝ) (z : C(Icc (0:ℝ) d.T,ℝ)) := z (scalarTimeClamp d.T d.T_pos.le t)
  have hX : Measurable (Function.uncurry X) := by unfold Function.uncurry X; fun_prop
  have hme (t) : Measurable (X t) := hX.comp (measurable_const.prodMk measurable_id)
  have hinit : (Z.ν : Measure _).map (X 0) = (μ : Measure (ℝ × ℝ)).fst := by
    change (Z.Q 0 : Measure ℝ) = _
    rw [show Z.Q 0 = μ.map Prod.fst from Z.initial]
    rfl
  have hx (z) : Tendsto (fun n => X (S.t n) z) atTop (𝓝 (X 0 z)) :=
    ((z.continuous.comp (scalarTimeClamp _ _).continuous).tendsto 0).comp S.tends
  have hi := S.direct_initialization μ hμ hε (Z.ν : Measure _) (X 0) (hme 0) hinit
    (fun n => Z.Q (S.t n)) (fun n => X (S.t n)) (fun n => hme _) (fun _ => rfl) hx (half_pos hδ)
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hm.continuousOn (s := Icc 0 d.T))
  let F : Basis P ι := ⟨S.test,S.L,S.hL⟩
  let C := (R + F.testNorm) / ε
  have he : Tendsto (fun n => (Fintype.card ι : ℝ) * C * ‖m (S.t n) - S.initial μ‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,h₀,sub_self,norm_zero,mul_zero] using
      ((((hm.tendsto 0).comp S.tends).sub_const (S.initial μ)).norm.const_mul
        ((Fintype.card ι : ℝ) * C))
  filter_upwards [hi,he.eventually (gt_mem_nhds (half_pos hδ))] with n hn herr
  obtain ⟨w,hw,hb⟩ := hn
  rw [← S.starting_family] at hw hb
  let W := S.window n
  have hw' : F.Fits W := ⟨rfl,rfl⟩
  have hv := F.projection_bound hw' (S.t n) (Z.Q (S.t n)) hε (hR _ (Ioc_subset_Icc_self (S.ht n)))
  have hh := compare_energy _ _ hε ((W.family (S.t n)).project_spec (Z.Q (S.t n)) hε
    (m (S.t n))) hw hv
  exact hh.trans ((add_le_add hb herr.le).trans_eq (by ring))

end
end LSV.Interval.Direct
