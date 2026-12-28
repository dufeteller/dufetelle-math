/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpTopAnalytic

/-! Local inversion of the square increment for a bounded bilinear product. -/

open Filter
open scoped Topology NNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem squareIncrement_regular (M : E →L[ℝ] E →L[ℝ] E) :
    let F (u : E) := (2 : ℝ) • u + M u u
    AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧ ∃ d : E ≃L[ℝ] E, HasStrictFDerivAt F (d : E →L[ℝ] E) 0 := by
  intro F
  let d : E ≃L[ℝ] E :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E 2 (by norm_num)
      continuous_toFun := continuous_const_smul (2 : ℝ)
      continuous_invFun := continuous_const_smul (2 : ℝ)⁻¹ }
  let L : E →L[ℝ] E := d
  let I := ContinuousLinearMap.id ℝ E
  have ha : AnalyticAt ℝ (fun u : E => M u u) 0 :=
    (M.analyticAt_bilinear ((I.prod I) 0)).comp ((I.prod I).analyticAt 0)
  refine ⟨(L.analyticAt 0).add ha,by simp [F],d,?_⟩
  have hd := M.hasStrictFDerivAt_of_bilinear (hasStrictFDerivAt_id (0 : E))
    (hasStrictFDerivAt_id (0 : E))
  apply (L.hasStrictFDerivAt.add hd).congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  change L u + (M 0 u + M u 0) = L u
  rw [map_zero,zero_apply,map_zero,add_zero,add_zero]

/-- Every bounded bilinear product on a real Banach space admits a local
analytic square increment at zero. No algebra or associativity is needed. -/
theorem exists_analyticSquareIncrement [CompleteSpace E] (M : E →L[ℝ] E →L[ℝ] E) :
    ∃ f : E → E, AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0 : E), (2 : ℝ) • f x + M (f x) (f x) = x := by
  let F (u : E) := (2 : ℝ) • u + M u u
  obtain ⟨ha,h₀,d,hd⟩ := squareIncrement_regular M
  have hr : HasStrictFDerivAt F (d : E →L[ℝ] E) 0 := hd
  have hz : F 0 = 0 := h₀
  let f := hr.localInverse F d 0
  have hfa : AnalyticAt ℝ f (F 0) := analyticAt_localInverse_of_strict ha hr
  have hf₀ : f (F 0) = 0 := hr.localInverse_apply_image
  have he : ∀ᶠ x in 𝓝 (F 0), F (f x) = x := hr.eventually_right_inverse
  rw [hz] at hfa hf₀ he
  exact ⟨f,hfa,hf₀,he⟩

/-- A local right inverse tending to zero has a convergent expansion at zero
whenever the derivative there is a continuous linear equivalence. -/
theorem analyticInverse_zero {F f : E → E} (h₀ : F 0 = 0)
    (ha : AnalyticAt ℝ F 0) {d : E ≃L[ℝ] E} (hd : HasStrictFDerivAt F (d : E →L[ℝ] E) 0)
    (hf : Tendsto f (𝓝 0) (𝓝 0)) (hr : ∀ᶠ x in 𝓝 (0 : E), F (f x) = x) :
    AnalyticAt ℝ f 0 := by
  have ht : Tendsto F (𝓝 0) (𝓝 0) := by
    simpa only [h₀] using ha.continuousAt.tendsto
  obtain ⟨s,hz,ho,hs⟩ := hd.approximates_deriv_on_open_nhds
  have hinj := hs.injOn (d.subsingleton_or_nnnorm_symm_pos.imp id fun h =>
    NNReal.half_lt_self (ne_of_gt (inv_pos.mpr h)))
  have hl : ∀ᶠ x in 𝓝 (0 : E), f (F x) = x := by
    have hu : ∀ᶠ x in 𝓝 (0 : E), x ∈ s := ho.mem_nhds hz
    filter_upwards [hu,(hf.comp ht).eventually hu,ht.eventually hr] with x hx hfx he
    exact hinj hfx hx he
  obtain ⟨p,hp⟩ := ha
  have h₁ : p 1 = (continuousMultilinearCurryFin1 ℝ E E).symm d := by
    apply (continuousMultilinearCurryFin1 ℝ E E).injective
    exact hp.hasFDerivAt.unique hd.hasFDerivAt
  let q := p.leftInv d 0
  have hq : 0 < q.radius :=
    FormalMultilinearSeries.radius_leftInv_pos_of_radius_pos hp.radius_pos h₁
  have hid : HasFPowerSeriesAt (ContinuousLinearMap.id ℝ E) (q.comp p) 0 := by
    unfold q
    rw [FormalMultilinearSeries.leftInv_comp _ _ _ h₁]
    exact (ContinuousLinearMap.id ℝ E).hasFPowerSeriesAt 0
  have hcomp : HasFPowerSeriesAt (f ∘ F) (q.comp p) 0 :=
    hid.congr (hl.mono fun _ he => he.symm)
  have hs₁ : ∀ᶠ y in 𝓝 (0 : E), HasSum (fun n => q n (fun _ => F y)) (f (F y)) := by
    simpa only [zero_add,h₀,sub_zero] using hcomp.eventually_hasSum_of_comp hp hq
  have hs₂ : ∀ᶠ x in 𝓝 (0 : E), HasSum (fun n => q n (fun _ => x)) (f x) := by
    filter_upwards [hf.eventually hs₁,hr] with x hx he
    rwa [he] at hx
  obtain ⟨r,hr₀,hball⟩ := EMetric.mem_nhds_iff.mp hs₂
  refine ⟨q,min r q.radius,min_le_right _ _,lt_min hr₀ hq,fun {x} hx => ?_⟩
  rw [zero_add]
  exact hball (Metric.eball_subset_eball (min_le_left r q.radius) hx)

/-- In an incomplete normed space, the local inverse need not exist.
If a square increment is already available and tends to zero, its expansion
converges in the original space by formal inversion of the quadratic map. -/
theorem analyticAt_squareIncrement_of_rightInverse (M : E →L[ℝ] E →L[ℝ] E) (f : E → E)
    (hf : Tendsto f (𝓝 0) (𝓝 0))
    (hr : ∀ᶠ x in 𝓝 (0 : E), (2 : ℝ) • f x + M (f x) (f x) = x) :
    AnalyticAt ℝ f 0 := by
  obtain ⟨ha,h₀,_,hd⟩ := squareIncrement_regular M
  exact analyticInverse_zero h₀ ha hd hf hr

/-- An isometric embedding transports the limit and the quadratic identity
from a larger space. Formal inversion then gives analyticity in the original
normed space, even if its image is not closed. -/
theorem analyticAt_squareIncrement_of_isometry
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (M : E →L[ℝ] E →L[ℝ] E) (N : B →L[ℝ] B →L[ℝ] B) (L : E →ₗᵢ[ℝ] B)
    (hM : ∀ u v, L (M u v) = N (L u) (L v))
    (f : E → E) (g : E → B) (hg : ContinuousAt g 0) (hg₀ : g 0 = 0)
    (he : g =ᶠ[𝓝 0] L ∘ f)
    (hr : ∀ᶠ x in 𝓝 (0 : E), (2 : ℝ) • g x + N (g x) (g x) = L x) :
    AnalyticAt ℝ f 0 := by
  apply analyticAt_squareIncrement_of_rightInverse M
  · rw [L.isometry.tendsto_nhds_iff,map_zero]
    simpa only [hg₀] using hg.tendsto.congr' he
  · filter_upwards [hr,he] with x hx h
    apply L.injective
    rw [map_add,map_smul,hM]
    rwa [h] at hx

end DufetelleMath.Analysis
