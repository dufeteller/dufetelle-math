/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SectionCalculus
import LSV.Interval.TargetSections

/-!
# Calculus of one-dimensional sections on the price line

Weak differentiation is applied to locally absolutely continuous
representatives. The lower bound on a denominator is only used on
one fixed finite system. Nothing here imposes a lower bound at the
limit or assumes continuity of the given Borel versions.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

namespace SectionDerivative
variable {f g F G : ℝ → ℝ}

theorem line (h : SectionDerivative univ f F) :
    ∃ u : ℝ → ℝ, u =ᵐ[volume] f ∧ Continuous u ∧
      (∀ a b, AbsolutelyContinuousOnInterval u a b) ∧
      ∀ᵐ x ∂volume, HasDerivAt u (F x) x := by
  simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const] at h
  obtain ⟨u,he,hc,hd⟩ := h
  refine ⟨u,he,?_,hc,hd⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  have hn : uIcc (x-1) (x+1) ∈ 𝓝 x := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_mem_nhds (by linarith) (by linarith)
  exact ((hc _ _).continuousOn x (mem_of_mem_nhds hn)).continuousAt hn

theorem replace (h : SectionDerivative univ f F) (he : f =ᵐ[volume] g) (hd : F =ᵐ[volume] G) :
    SectionDerivative univ g G := by
  obtain ⟨u,hu,_,ha,hb⟩ := h.line
  simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
  exact ⟨u,hu.trans he,ha,(hb.and hd).mono fun _ h' => h'.2 ▸ h'.1⟩

theorem sub (hf : SectionDerivative univ f F) (hg : SectionDerivative univ g G) :
    SectionDerivative univ (fun x => f x - g x) (fun x => F x - G x) := by
  obtain ⟨u,hu,_,ha,hb⟩ := hf.line
  obtain ⟨v,hv,_,hc,hd⟩ := hg.line
  simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
  exact ⟨u-v,hu.sub hv,fun a b => (ha a b).sub (hc a b),
    (hb.and hd).mono fun _ h' => h'.1.sub h'.2⟩

theorem smooth_line (hf : ContDiff ℝ 1 f) (hd : ∀ x, HasDerivAt f (F x) x) :
    SectionDerivative univ f F :=
  ⟨f,Filter.EventuallyEq.rfl,fun _ _ _ _ => hf.contDiffOn.absolutelyContinuousOnInterval,
    ae_of_all _ hd⟩

theorem exp_of_log (h : SectionDerivative univ (fun x => log (f x)) F) (hp : ∀ x, 0 < f x) :
    SectionDerivative univ f (fun x => f x * F x) := by
  obtain ⟨u,hu,_,ha,hb⟩ := h.line
  have he : Real.exp ∘ u =ᵐ[volume] f :=
    hu.mono fun x hx => (congrArg Real.exp hx).trans (exp_log (hp x))
  simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
  refine ⟨Real.exp ∘ u,he,fun a b => ?_,?_⟩
  · obtain ⟨K,hK⟩ := (ha a b).exists_bound
    obtain ⟨M,hM⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
      one_ne_zero (convex_Icc (-K) K) isCompact_Icc
    exact hM.comp_absolutelyContinuousOnInterval
      (fun x hx => abs_le.mp (hK x hx)) (ha a b)
  · filter_upwards [hb,he] with x hx hx'
    rw [← hx']
    exact hx.exp

theorem div (hf : SectionDerivative univ f F) (hg : SectionDerivative univ g G)
    {c : ℝ} (hc : 0 < c) (hl : ∀ x, c ≤ g x) :
    SectionDerivative univ (fun x => f x / g x)
      (fun x => (F x * g x - f x * G x) / g x ^ 2) := by
  obtain ⟨u,hu,_,ha,hb⟩ := hf.line
  obtain ⟨v,hv,hv',hk,hd⟩ := hg.line
  have hmax : (fun x => max c (v x)) = v := by
    apply Measure.eq_of_ae_eq (μ := volume) _ (continuous_const.max hv') hv'
    filter_upwards [hv] with x hx
    exact max_eq_right (hx.symm ▸ hl x)
  have hlo (x : ℝ) : c ≤ v x := max_eq_right_iff.mp (congrFun hmax x)
  simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
  refine ⟨u/v,hu.div hv,fun a b => ?_,?_⟩
  · obtain ⟨K,hK⟩ := (hk a b).exists_bound
    have hm : ContDiffOn ℝ 1 (fun z : ℝ => z⁻¹) (Icc c K) :=
      contDiffOn_id.inv fun _ hx => (hc.trans_le hx.1).ne'
    obtain ⟨M,hM⟩ := hm.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    have hmap : MapsTo v (uIcc a b) (Icc c K) :=
      fun x hx => ⟨hlo x,(le_abs_self _).trans (hK x hx)⟩
    rw [div_eq_mul_inv]
    exact (ha a b).mul (hM.comp_absolutelyContinuousOnInterval hmap (hk a b))
  · filter_upwards [hu,hv,hb,hd] with x h₁ h₂ h₃ h₄
    rw [← h₁,← h₂]
    exact h₃.div h₄ (hc.trans_le (hlo x)).ne'

end SectionDerivative
end
end LSV.Interval
