/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerPrimitive
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Zero-trace indefinite integration of Bochner L² fields. -/

open MeasureTheory Set intervalIntegral
open scoped ENNReal Topology

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

omit [NormedSpace ℝ E] [NullSingletonClass μ] in
private theorem integral_norm_le_L2 (f : Lp E 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ * Real.sqrt (μ univ).toReal := by
  have meas := Lp.aestronglyMeasurable f
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) meas
  rw [eLpNorm_one_eq_lintegral_enorm meas] at H
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (2 : ℝ)⁻¹ := by norm_num
  rw [hexp] at H
  have hf : μ univ ^ ((2 : ℝ)⁻¹) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _)
  have R := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hf) H
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Lp.norm_def, ← integral_norm_eq_lintegral_enorm meas, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow] at R

omit [NullSingletonClass μ] in
private theorem norm_timePrimitive_le (f : Lp E 2 μ) (a t : ℝ) :
    ‖∫ x in a..t, f x ∂μ‖ ≤ ‖f‖ * Real.sqrt (μ univ).toReal := by
  have hi : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  calc
    _ ≤ ∫ x in uIoc a t, ‖f x‖ ∂μ := norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ x, ‖f x‖ ∂μ :=
      setIntegral_le_integral hi.norm (ae_of_all _ fun x => norm_nonneg (f x))
    _ ≤ _ := integral_norm_le_L2 f

private theorem timePrimitive_memLp (f : Lp E 2 μ) (a : ℝ) :
    MemLp (fun t => ∫ x in a..t, f x ∂μ) 2 μ := by
  have hi : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  exact MemLp.of_bound (hi.continuous_primitive a).aestronglyMeasurable _ (ae_of_all _ (norm_timePrimitive_le f a))

private theorem norm_toLp_timePrimitive_le (f : Lp E 2 μ) (a : ℝ) :
    ‖(timePrimitive_memLp f a).toLp (fun t => ∫ x in a..t, f x ∂μ)‖ ≤ (μ univ).toReal * ‖f‖ := by
  have eq := MemLp.coeFn_toLp (timePrimitive_memLp f a)
  have hB : 0 ≤ ‖f‖ * Real.sqrt (μ univ).toReal := by positivity
  have h := Lp.norm_le_of_ae_bound hB (eq.mono (fun t ht => by rw [ht]; exact norm_timePrimitive_le f a t))
  have hM : (measureUnivNNReal μ : ℝ) = (μ univ).toReal := rfl
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [hM,htwo, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow] at h
  refine h.trans_eq ?_
  rw [mul_left_comm, Real.mul_self_sqrt ENNReal.toReal_nonneg, mul_comm]

/-- The indefinite integral from `a`, acting on Bochner L² classes for a finite
atomless time measure. The output is represented by a continuous primitive. -/
noncomputable def timePrimitiveLp (a : ℝ) : Lp E 2 μ →L[ℝ] Lp E 2 μ := by
  let P (f : Lp E 2 μ) := (timePrimitive_memLp f a).toLp (fun t => ∫ x in a..t, f x ∂μ)
  have eq (f : Lp E 2 μ) : P f =ᵐ[μ] fun t => ∫ x in a..t, f x ∂μ := MemLp.coeFn_toLp _
  let L : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ :=
    { toFun := P
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [eq (f + g), eq f, eq g, Lp.coeFn_add (P f) (P g)] with t hfg hf hg h
        rw [hfg,h]
        change (∫ x in a..t, (f + g) x ∂μ) = (P f) t + (P g) t
        rw [hf,hg]
        calc
          _ = ∫ x in a..t, f x + g x ∂μ := integral_congr_ae_restrict
            (ae_restrict_of_ae (Lp.coeFn_add f g))
          _ = _ := integral_add ((Lp.memLp f).integrable (by norm_num)).intervalIntegrable
            ((Lp.memLp g).integrable (by norm_num)).intervalIntegrable
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [eq (c • f), eq f, Lp.coeFn_smul c (P f)] with t hcf hf h
        change (P (c • f)) t = (c • P f) t
        rw [hcf,h]
        change (∫ x in a..t, (c • f) x ∂μ) = c • (P f) t
        rw [hf]
        calc
          _ = ∫ x in a..t, c • f x ∂μ := integral_congr_ae_restrict
            (ae_restrict_of_ae (Lp.coeFn_smul c f))
          _ = _ := intervalIntegral.integral_smul c (fun x => f x) }
  refine L.mkContinuous (μ univ).toReal fun f => ?_
  exact norm_toLp_timePrimitive_le f a

/-- A representative of the primitive is the Bochner integral of the input
on the initial interval. -/
theorem timePrimitiveLp_coe (a : ℝ) (f : Lp E 2 μ) :
    timePrimitiveLp a f =ᵐ[μ] fun t => ∫ x in a..t, f x ∂μ :=
  MemLp.coeFn_toLp (timePrimitive_memLp f a)

/-- The primitive costs at most the total time mass in the Bochner L² norm. -/
theorem norm_timePrimitiveLp_le (a : ℝ) : ‖(timePrimitiveLp a : Lp E 2 μ →L[ℝ] Lp E 2 μ)‖ ≤ (μ univ).toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f => ?_
  exact norm_toLp_timePrimitive_le f a

/-- The absolutely continuous primitive determines its derivative on a
finite time interval. -/
theorem timePrimitiveLp_eq_zero_imp_eq_zero [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) (w : Lp E 2 (volume.restrict (Ioc 0 T)))
    (hzero : timePrimitiveLp 0 w = 0) : w = 0 := by
  let μ := volume.restrict (Ioc 0 T)
  let G (t : ℝ) : E := ∫ s in 0..t, w s
  have iW : IntervalIntegrable (fun s => w s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ((Lp.memLp w).integrable (by norm_num))
  have ez := timePrimitiveLp_coe 0 w
  rw [hzero] at ez
  have hG : G =ᵐ[μ] fun _ => 0 := by
    filter_upwards [ez, Lp.coeFn_zero E 2 μ,
      ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with t ht h₀ htI
    change (∫ s in 0..t, w s) = 0
    rw [intervalIntegral.integral_of_le htI.1.le, ← Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right htI.2),
      ← intervalIntegral.integral_of_le htI.1.le, ← ht, h₀]
    rfl
  have cG : ContinuousOn G (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff' (by finiteness)).mp iW)
  have hG' : G =ᵐ[volume.restrict (Ioo 0 T)] fun _ => 0 := by rwa [restrict_Ioo_eq_restrict_Ioc]
  have eG : EqOn G (fun _ => 0) (Ioo 0 T) :=
    Measure.eqOn_Ioo_of_ae_eq volume hG' (cG.mono Ioo_subset_Icc_self) continuousOn_const
  have hw : (fun t => w t) =ᵐ[volume.restrict (Ioo 0 T)] fun _ => 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) T) measurableSet_Ioo,
      ae_restrict_of_ae (s := Ioo (0 : ℝ) T) iW.ae_hasDerivAt_integral] with t ht hd
    have hNear : G =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact eG hs
    have hd' : HasDerivAt G (w t) t := hd (by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self ht) 0 left_mem_uIcc
    exact hd'.unique ((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq hNear)
  have hw' : (fun t => w t) =ᵐ[μ] fun _ => 0 := by simpa only [restrict_Ioo_eq_restrict_Ioc] using hw
  exact Lp.ext (hw'.trans (Lp.coeFn_zero E 2 μ).symm)

/-- On the product of a Bochner L² value field and a Bochner L² derivative
field, this kernel imposes the zero-trace primitive relation in the target
space of the continuous inclusion. -/
noncomputable def zeroTraceTimeGraph {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : H →L[ℝ] E) (a : ℝ) : Submodule ℝ (Lp H 2 μ × Lp E 2 μ) :=
  ((J.compLpL 2 μ).comp (ContinuousLinearMap.fst ℝ (Lp H 2 μ) (Lp E 2 μ)) -
    (timePrimitiveLp a).comp (ContinuousLinearMap.snd ℝ (Lp H 2 μ) (Lp E 2 μ))).ker

/-- The zero-trace relation in Bochner spaces is the almost-everywhere
identity with the Bochner primitive of the derivative coordinate. -/
theorem mem_zeroTraceTimeGraph {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : H →L[ℝ] E) (a : ℝ) (u : Lp H 2 μ) (w : Lp E 2 μ) :
    (u,w) ∈ zeroTraceTimeGraph J a ↔ ∀ᵐ t ∂μ, J (u t) = ∫ s in a..t, w s ∂μ := by
  change (J.compLpL 2 μ u - timePrimitiveLp a w = 0) ↔ _
  rw [sub_eq_zero, Lp.ext_iff]
  refine Filter.eventually_congr ?_
  filter_upwards [J.coeFn_compLpL u, timePrimitiveLp_coe a w] with t hu hw
  rw [hu,hw]

/-- The zero-trace graph is closed in the product of the two Bochner spaces. -/
theorem isClosed_zeroTraceTimeGraph {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : H →L[ℝ] E) (a : ℝ) : IsClosed (zeroTraceTimeGraph (μ := μ) J a : Set (Lp H 2 μ × Lp E 2 μ)) :=
  ContinuousLinearMap.isClosed_ker _

/-- If the values and the dual fields take values in Banach spaces, the
zero-trace graph is a Banach space with the inherited product norm. -/
theorem completeSpace_zeroTraceTimeGraph {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] [CompleteSpace E] (J : H →L[ℝ] E) (a : ℝ) :
    CompleteSpace (zeroTraceTimeGraph (μ := μ) J a) :=
  (isClosed_zeroTraceTimeGraph J a).completeSpace_coe

section GraphMap

variable {H K F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Commuting maps on the value and derivative coordinates preserve the
zero initial trace. -/
noncomputable def zeroTraceTimeGraphMap [CompleteSpace E] [CompleteSpace F]
    (J : H →L[ℝ] E) (J' : K →L[ℝ] F) (a : ℝ)
    (P : H →L[ℝ] K) (Q : E →L[ℝ] F) (h : J'.comp P = Q.comp J) :
    zeroTraceTimeGraph (μ := μ) J a →L[ℝ] zeroTraceTimeGraph (μ := μ) J' a := by
  let R := ((P.compLpL 2 μ).comp (ContinuousLinearMap.fst ℝ (Lp H 2 μ) (Lp E 2 μ))).prod
    ((Q.compLpL 2 μ).comp (ContinuousLinearMap.snd ℝ (Lp H 2 μ) (Lp E 2 μ)))
  refine (R.comp (zeroTraceTimeGraph (μ := μ) J a).subtypeL).codRestrict _ (fun g => ?_)
  change (P.compLpL 2 μ g.val.1, Q.compLpL 2 μ g.val.2) ∈ zeroTraceTimeGraph J' a
  apply (mem_zeroTraceTimeGraph J' a _ _).mpr
  have hg := (mem_zeroTraceTimeGraph J a g.val.1 g.val.2).mp g.prop
  have hQ := Q.coeFn_compLpL g.val.2
  filter_upwards [hg, P.coeFn_compLpL g.val.1] with t ht htP
  rw [htP]
  calc
    J' (P (g.val.1 t)) = Q (J (g.val.1 t)) := DFunLike.congr_fun h _
    _ = Q (∫ s in a..t, g.val.2 s ∂μ) := congrArg Q ht
    _ = ∫ s in a..t, Q (g.val.2 s) ∂μ :=
      (Q.intervalIntegral_comp_comm ((Lp.memLp g.val.2).integrable (by norm_num)).intervalIntegrable).symm
    _ = ∫ s in a..t, (Q.compLpL 2 μ g.val.2 : Lp F 2 μ) s ∂μ :=
      integral_congr_ae_restrict (ae_restrict_of_ae hQ.symm)

/-- The map of zero-trace graphs acts on the two Bochner coordinates separately. -/
theorem zeroTraceTimeGraphMap_coe [CompleteSpace E] [CompleteSpace F]
    (J : H →L[ℝ] E) (J' : K →L[ℝ] F) (a : ℝ)
    (P : H →L[ℝ] K) (Q : E →L[ℝ] F) (h : J'.comp P = Q.comp J)
    (g : zeroTraceTimeGraph (μ := μ) J a) :
    (zeroTraceTimeGraphMap J J' a P Q h g).val = (P.compLpL 2 μ g.val.1, Q.compLpL 2 μ g.val.2) := rfl

end GraphMap

/-- Exponential reweighting preserves the zero-trace time graph and
adds the expected order-zero term to the time derivative. -/
theorem exists_zeroTraceTimeGraph_exp {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J : H →L[ℝ] E) {T : ℝ} (a : ℝ)
    (g : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0) :
    let μ := volume.restrict (Ioc 0 T)
    ∃ G : zeroTraceTimeGraph (μ := μ) J 0,
      (∀ᵐ t ∂μ, G.val.1 t = Real.exp (a * t) • g.val.1 t) ∧
      (∀ᵐ t ∂μ, G.val.2 t = Real.exp (a * t) • (g.val.2 t + a • J (g.val.1 t))) := by
  intro μ
  let e (t : ℝ) := Real.exp (a * t)
  let U (t : ℝ) := e t • g.val.1 t
  let W (t : ℝ) := e t • (g.val.2 t + a • J (g.val.1 t))
  have iU : MemLp U 2 μ := memLp_exp_smul_on_interval a (Lp.memLp g.val.1)
  have iW : MemLp W 2 μ := memLp_exp_smul_on_interval a
    ((Lp.memLp g.val.2).add ((J.comp_memLp' (Lp.memLp g.val.1)).const_smul a))
  let u := iU.toLp U
  let w := iW.toLp W
  have eu : u =ᵐ[μ] U := MemLp.coeFn_toLp iU
  have ew : w =ᵐ[μ] W := MemLp.coeFn_toLp iW
  have eg := (mem_zeroTraceTimeGraph J 0 g.val.1 g.val.2).mp g.prop
  have egG : (u,w) ∈ zeroTraceTimeGraph J 0 := by
    apply (mem_zeroTraceTimeGraph J 0 u w).mpr
    filter_upwards [eu, eg, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht hP htI
    rw [ht, show J (U t) = e t • J (g.val.1 t) from J.map_smul _ _, hP]
    have he (s : ℝ) (hs : s ∈ Icc 0 T)
        (f : ℝ → E) : (∫ r in 0..s, f r ∂μ) = ∫ r in 0..s, f r := by
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hs.2)]
    have hr := he t (Ioc_subset_Icc_self htI) (fun r => g.val.2 r)
    have hw := he t (Ioc_subset_Icc_self htI) (fun r => w r)
    change e t • (∫ r in 0..t, g.val.2 r ∂μ) = ∫ r in 0..t, w r ∂μ
    rw [hr, hw]
    have iW₀ : IntegrableOn (fun r => g.val.2 r) (Ioc 0 T) volume :=
      (Lp.memLp g.val.2).integrable (by norm_num)
    have iw : IntervalIntegrable (fun r => g.val.2 r) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htI.1.le).mpr
        (iW₀.mono_set (Ioc_subset_Ioc_right htI.2))
    rw [exp_smul_bochner_primitive a (fun r => g.val.2 r) htI.1.le iw]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le htI.1.le]
    apply ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right htI.2))
    filter_upwards [eg, ew, ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with s hgs hws hs
    rw [hws]
    change e s • (g.val.2 s + a • (∫ r in 0..s, g.val.2 r)) =
      e s • (g.val.2 s + a • J (g.val.1 s))
    have hgs' : J (g.val.1 s) = ∫ r in 0..s, g.val.2 r :=
      hgs.trans (he s (Ioc_subset_Icc_self hs) (fun r => g.val.2 r))
    rw [hgs']
  exact ⟨⟨(u,w), egG⟩, eu, ew⟩


end DufetelleMath.Analysis
