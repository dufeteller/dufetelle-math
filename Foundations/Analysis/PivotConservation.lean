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

/-- A time-varying test whose pivot derivative cancels the weak time
equation conserves the zero pairing at every date. The derivative only
needs to be known after pairing in the pivot. -/
theorem zeroTracePivotTrace_conserved (g : G) (p : ℝ → V) (hp : ContinuousOn p Θ)
    {K : ℝ} (hK : ∀ s ∈ Θ, ∀ t ∈ Θ, ‖S (p s) - S (p t)‖ ≤ K*‖s-t‖)
    (hd : ∀ᵐ t ∂τ, HasDerivAt (fun s => ⟪S (g.val.1 t), S (p s)⟫_ℝ) (-g.val.2 t (p t)) t)
    (t : Θ) : ⟪Tr[g] t, S (p t.val)⟫_ℝ = 0 := by
  have hw : IntervalIntegrable (fun s => g.val.2 s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      ((Lp.memLp g.val.2).integrable (by norm_num))
  let a := (fun r : ℝ => ∫ s in (0 : ℝ)..r, g.val.2 s)
  have hb (s : ℝ) (hs : s ∈ Θ) (r : ℝ) (hr : r ∈ Θ) :
      ‖a r (p s) - a r (p r)‖ ≤ ‖Tr[g]‖ * K * ‖s-r‖ := by
    have e (v : V) : a r v = ⟪tr[g,r], S v⟫_ℝ := zeroTracePivotTrace_dual_primitive hT S g r hr v
    rw [e,e,← inner_sub_right, mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul ((Tr[g]).norm_coe_le_norm _)
      (hK s hs r hr) (norm_nonneg _) (norm_nonneg _))
  have he := (mem_timeContinuousImageGraph_iff hT.le S (Tr[g]) g.val.1).mp
    (zeroTracePivotTrace_spec hT.le S g).2.1
  have hD : ∀ᵐ r ∂volume.restrict (Ioo 0 T), ∃ w : V →L[ℝ] ℝ, HasDerivAt a w r ∧
      HasDerivAt (fun s => a r (p s)) (-w (p r)) r := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hw.ae_hasDerivAt_integral,he,hd]
      with r hr hder htr hd'
    have hr' := Ioc_subset_Icc_self hr
    refine ⟨g.val.2 r,hder (by rw [uIcc_of_le hT.le]; exact hr') 0 left_mem_uIcc,?_⟩
    have eq : (fun s => a r (p s)) = (fun s => ⟪S (g.val.1 r), S (p s)⟫_ℝ) := by
      funext s
      exact (zeroTracePivotTrace_dual_primitive hT S g r hr' _).trans
        (congrArg (fun v => ⟪v, S (p s)⟫_ℝ) htr)
    rwa [eq]
  have h := dual_test_constant_of_cancellation hT.le
    (absolutelyContinuousOnInterval_vectorPrimitive hT.le _ hw) hp hb hD t.val t.prop
  rw [zeroTracePivotTrace_dual_primitive hT S g t.val t.prop,
    clampTimeInterval_apply_of_mem hT.le t.prop, intervalIntegral.integral_same] at h
  exact h

end DufetelleMath.Analysis
