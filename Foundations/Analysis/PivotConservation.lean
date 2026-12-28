/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DualTest

/-! Time-dependent conservation tests on a continuous pivot trace. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval RealInnerProductSpace

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 < T) (S : V →L[ℝ] H)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "G" => zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0
local notation "Tr[" g "]" => zeroTracePivotTrace hT.le S g
local notation "tr[" g "," t "]" => Tr[g] (clampTimeInterval hT.le t)

/-- The primitive in the energy dual evaluates on every spatial test
as the pairing with the actual trace, also at exceptional dates. -/
theorem zeroTracePivotTrace_dual_primitive (g : G) (t : ℝ) (ht : t ∈ Θ) (p : V) :
    ((fun r : ℝ => ∫ s in (0 : ℝ)..r, g.val.2 s)) t p = ⟪tr[g,t], S p⟫_ℝ := by
  have hw : IntervalIntegrable (fun s => g.val.2 s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      ((Lp.memLp g.val.2).integrable (by norm_num))
  let a := (fun r : ℝ => ∫ s in (0 : ℝ)..r, g.val.2 s)
  let u := fun s : ℝ => tr[g,s]
  have hu : Continuous u := (Tr[g]).continuous.comp (clampTimeInterval hT.le).continuous
  have ha : ContinuousOn a Θ := by
    rw [← uIcc_of_le hT.le]
    exact (absolutelyContinuousOnInterval_vectorPrimitive hT.le _ hw).continuousOn
  have ht₀ := (mem_timeContinuousImageGraph_iff hT.le S (Tr[g]) g.val.1).mp
    (zeroTracePivotTrace_spec hT.le S g).2.1
  have hg := (mem_zeroTraceTimeGraph (hilbertPivotMass S) 0 g.val.1 g.val.2).mp g.property
  have he : (fun s => a s p) =ᵐ[volume.restrict (Ioo 0 T)] fun s => ⟪u s, S p⟫_ℝ := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ht₀,hg,ae_restrict_mem measurableSet_Ioc] with s hs hg' hi
    have e : hilbertPivotMass S (g.val.1 s) = a s := by
      change hilbertPivotMass S (g.val.1 s) = ∫ r in (0 : ℝ)..s, g.val.2 r
      rw [hg',intervalIntegral.integral_of_le hi.1.le,intervalIntegral.integral_of_le hi.1.le,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hi.2)]
    change a s p = ⟪tr[g,s], S p⟫_ℝ
    rw [← e,show tr[g,s] = S (g.val.1 s) from hs,hilbertPivotMass_apply]
  have hl : ContinuousOn (fun s => a s p) Θ := ha.clm_apply continuousOn_const
  have hr : ContinuousOn (fun s => ⟪u s, S p⟫_ℝ) Θ := (hu.inner continuous_const).continuousOn
  have ho := Measure.eqOn_Ioo_of_ae_eq volume he (hl.mono Ioo_subset_Icc_self) (hr.mono Ioo_subset_Icc_self)
  exact ho.of_subset_closure hl hr Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne]) ht

/-- A fixed initial pivot plus a zero-trace evolution satisfies the
integrated weak identity at every date, including both endpoints. -/
theorem zeroTracePivotTrace_balance (u₀ : H) (g : G) (p : ℝ → V) (b : ℝ → ℝ)
    (hp : ContinuousOn p Θ)
    {K : ℝ} (hK : ∀ s ∈ Θ, ∀ t ∈ Θ, ‖S (p s) - S (p t)‖ ≤ K*‖s-t‖)
    (hd : ∀ᵐ t ∂τ, HasDerivAt (fun s => ⟪u₀ + S (g.val.1 t), S (p s)⟫_ℝ)
      (b t - g.val.2 t (p t)) t) :
    IntegrableOn b (Ioc 0 T) ∧ ∀ t : Θ,
      ⟪u₀ + Tr[g] t, S (p t.val)⟫_ℝ - ⟪u₀, S (p 0)⟫_ℝ = ∫ r in Ioc 0 t.val, b r := by
  have hw : IntervalIntegrable (fun s => g.val.2 s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      ((Lp.memLp g.val.2).integrable (by norm_num))
  let e := (innerSL ℝ u₀).comp S
  let a (r : ℝ) := e + ∫ s in (0 : ℝ)..r, g.val.2 s
  have ha : AbsolutelyContinuousOnInterval a 0 T :=
    (contDiffOn_const (c := e) (n := 1) (𝕜 := ℝ)).absolutelyContinuousOnInterval.add
      (absolutelyContinuousOnInterval_vectorPrimitive hT.le _ hw)
  have eval (r : ℝ) (hr : r ∈ Θ) (v : V) : a r v = ⟪u₀ + tr[g,r],S v⟫_ℝ := by
    rw [inner_add_left]
    exact congrArg (⟪u₀,S v⟫_ℝ + ·) (zeroTracePivotTrace_dual_primitive hT S g r hr v)
  have hb (s : ℝ) (hs : s ∈ Θ) (r : ℝ) (hr : r ∈ Θ) :
      ‖a r (p s) - a r (p r)‖ ≤ (‖u₀‖ + ‖Tr[g]‖) * K * ‖s-r‖ := by
    rw [eval r hr,eval r hr,← inner_sub_right, mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul
      ((norm_add_le _ _).trans (add_le_add le_rfl ((Tr[g]).norm_coe_le_norm _)))
      (hK s hs r hr) (norm_nonneg _) (by positivity))
  have he := (mem_timeContinuousImageGraph_iff hT.le S (Tr[g]) g.val.1).mp
    (zeroTracePivotTrace_spec hT.le S g).2.1
  have hD : ∀ᵐ r ∂volume.restrict (Ioo 0 T), ∃ w : V →L[ℝ] ℝ, HasDerivAt a w r ∧
      HasDerivAt (fun s => a r (p s)) (b r - w (p r)) r := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hw.ae_hasDerivAt_integral,he,hd]
      with r hr hder htr hd'
    have hr' := Ioc_subset_Icc_self hr
    refine ⟨g.val.2 r,(hder (by rw [uIcc_of_le hT.le]; exact hr') 0 left_mem_uIcc).const_add e,?_⟩
    have eq : (fun s => a r (p s)) = (fun s => ⟪u₀ + S (g.val.1 r), S (p s)⟫_ℝ) := by
      funext s
      exact (eval r hr' _).trans (congrArg (fun v => ⟪u₀ + v,S (p s)⟫_ℝ) htr)
    rwa [eq]
  have h := dual_test_balance b hT.le ha hp hb hD
  refine ⟨h.1,fun t => ?_⟩
  have hi := h.2 t.val t.prop
  rw [eval t.val t.prop,clampTimeInterval_apply_of_mem hT.le t.prop] at hi
  have e₀ : a 0 = e := by simp only [a,intervalIntegral.integral_same,add_zero]
  rw [e₀] at hi
  exact hi

/-- A time-varying test whose pivot derivative cancels the weak time
equation conserves the zero pairing at every date. The derivative only
needs to be known after pairing in the pivot. -/
theorem zeroTracePivotTrace_conserved (g : G) (p : ℝ → V) (hp : ContinuousOn p Θ)
    {K : ℝ} (hK : ∀ s ∈ Θ, ∀ t ∈ Θ, ‖S (p s) - S (p t)‖ ≤ K*‖s-t‖)
    (hd : ∀ᵐ t ∂τ, HasDerivAt (fun s => ⟪S (g.val.1 t), S (p s)⟫_ℝ) (-g.val.2 t (p t)) t)
    (t : Θ) : ⟪Tr[g] t, S (p t.val)⟫_ℝ = 0 := by
  have h := (zeroTracePivotTrace_balance hT S 0 g p (fun _ => 0) hp hK
    (by simpa only [zero_add,zero_sub] using hd)).2 t
  simpa only [zero_add,inner_zero_left,sub_zero,integral_zero] using h

end DufetelleMath.Analysis
