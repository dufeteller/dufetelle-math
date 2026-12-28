/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PivotActionTrace

/-! Moving tests for propagation from arbitrary initial pivot data. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval RealInnerProductSpace ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "U" => (Lp V 2 τ : Type _)
local notation "B" => (U →L[ℝ] F)
local notation "P" => C(Icc (0 : ℝ) T,H)

/-- Integrated balance with a moving energy test whose image is
Lipschitz in the pivot. The initial state may be merely square integrable. -/
theorem IsPivotActionPropagation.balance {hT : 0 ≤ T}
    {S: V →L[ℝ] H} {L : B} {R : H →L[ℝ] P} {X : H →L[ℝ] U}
    (h : IsPivotActionPropagation hT S L R X) (u₀ : H) (p : ℝ → V) (b : ℝ → ℝ)
    (hp : ContinuousOn p Θ)
    {K : ℝ} (hK : ∀ s ∈ Θ, ∀ t ∈ Θ, ‖S (p s) - S (p t)‖ ≤ K*‖s-t‖)
    (hd : ∀ᵐ t ∂τ, HasDerivAt (fun s => ⟪S (X u₀ t), S (p s)⟫_ℝ)
      (b t - (-(L (X u₀))) t (p t)) t) :
    IntegrableOn b (Ioc 0 T) ∧ ∀ t : Θ,
      ⟪R u₀ t, S (p t.val)⟫_ℝ - ⟪u₀, S (p 0)⟫_ℝ = ∫ r in Ioc 0 t.val, b r := by
  have hw : IntervalIntegrable (fun s => (-(L (X u₀))) s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((Lp.memLp (-(L (X u₀)))).integrable (by norm_num))
  let e := initialPivotDual S u₀
  let a (r : ℝ) := e + ∫ s in (0 : ℝ)..r, (-(L (X u₀))) s
  have ha : AbsolutelyContinuousOnInterval a 0 T :=
    (contDiffOn_const (c := e) (n := 1) (𝕜 := ℝ)).absolutelyContinuousOnInterval.add
      (absolutelyContinuousOnInterval_vectorPrimitive hT _ hw)
  have eval (r : ℝ) (hr : r ∈ Θ) (v : V) : a r v = ⟪R u₀ (clampTimeInterval hT r),S v⟫_ℝ := by
    rw [clampTimeInterval_apply_of_mem hT hr]
    exact DFunLike.congr_fun (h.dual_primitive u₀ ⟨r,hr⟩).symm v
  have hb (s : ℝ) (hs : s ∈ Θ) (r : ℝ) (hr : r ∈ Θ) :
      ‖a r (p s) - a r (p r)‖ ≤ ‖R u₀‖ * K * ‖s-r‖ := by
    rw [eval r hr,eval r hr,← inner_sub_right, mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul ((R u₀).norm_coe_le_norm _)
      (hK s hs r hr) (norm_nonneg _) (norm_nonneg _))
  have he := (mem_timeContinuousImageGraph_iff hT S (R u₀) (X u₀)).mp (h.2.1 u₀)
  have hD : ∀ᵐ r ∂volume.restrict (Ioo 0 T), ∃ w : V →L[ℝ] ℝ, HasDerivAt a w r ∧
      HasDerivAt (fun s => a r (p s)) (b r - w (p r)) r := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hw.ae_hasDerivAt_integral,he,hd]
      with r hr hder htr hd'
    have hr' := Ioc_subset_Icc_self hr
    refine ⟨(-(L (X u₀))) r,(hder (by rw [uIcc_of_le hT]; exact hr') 0 left_mem_uIcc).const_add e,?_⟩
    have eq : (fun s => a r (p s)) = (fun s => ⟪S (X u₀ r), S (p s)⟫_ℝ) := by
      funext s
      exact (eval r hr' _).trans (congrArg (fun v => ⟪v,S (p s)⟫_ℝ) htr)
    rwa [eq]
  have h := dual_test_balance b hT ha hp hb hD
  refine ⟨h.1,fun t => ?_⟩
  have hi := h.2 t.val t.prop
  rw [eval t.val t.prop,clampTimeInterval_apply_of_mem hT t.prop] at hi
  have e₀ : a 0 = e := by simp only [a,intervalIntegral.integral_same,add_zero]
  rw [e₀] at hi
  exact hi

end DufetelleMath.Analysis
