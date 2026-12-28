/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.PositiveOccupationAverage
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Uniform terminal limits of the variance-weighted conditional density. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

/-- Hölder bounds the change of an integral when its factor and its
density both vary. A common density bound and an Lᑫ bound on the
density error give a uniform limit over all sampled strikes. -/
theorem tendstoUniformly_integral_terminal_variance_density
    {ι E Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : Filter ι)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (factor : ι → Ω → ℝ) (terminalFactor : Ω → ℝ)
    (density : ι → E → Ω → ℝ) (terminalDensity : E → Ω → ℝ)
    (bound : Ω → ℝ) (densityError : ι → Ω → ℝ)
    (hFactor : ∀ᶠ i in l, MemLp (factor i) (ENNReal.ofReal p) μ)
    (hTerminal : MemLp terminalFactor (ENNReal.ofReal p) μ)
    (hBound : MemLp bound (ENNReal.ofReal q) μ)
    (hError : ∀ i, MemLp (densityError i) (ENNReal.ofReal q) μ)
    (hm : ∀ i x, AEStronglyMeasurable (density i x) μ)
    (hmT : ∀ x, AEStronglyMeasurable (terminalDensity x) μ)
    (hDen : ∀ i x, ∀ᵐ w ∂μ, ‖density i x w‖ ≤ bound w)
    (hDiff : ∀ i x, ∀ᵐ w ∂μ, ‖density i x w-terminalDensity x w‖ ≤ densityError i w)
    (hFacLim : Tendsto (fun i => lpNorm (factor i-terminalFactor) (ENNReal.ofReal p) μ) l (𝓝 0))
    (hDenLim : Tendsto (fun i => lpNorm (densityError i) (ENNReal.ofReal q) μ) l (𝓝 0)) :
    TendstoUniformly (fun i x => ∫ w,factor i w*density i x w ∂μ)
      (fun x => ∫ w,terminalFactor w*terminalDensity x w ∂μ) l := by
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  have holder (X Y : Ω → ℝ) (hX : MemLp X (ENNReal.ofReal p) μ)
      (hY : MemLp Y (ENNReal.ofReal q) μ) :
      |∫ w,X w*Y w ∂μ| ≤ lpNorm X (ENNReal.ofReal p) μ * lpNorm Y (ENNReal.ofReal q) μ := by
    calc
      _ ≤ ∫ w,‖X w*Y w‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ _ := by
        simp_rw [norm_mul]
        rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top
          hX.aestronglyMeasurable,
          lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne' ENNReal.ofReal_ne_top
            hY.aestronglyMeasurable]
        simpa only [ENNReal.toReal_ofReal hpq.nonneg,ENNReal.toReal_ofReal hpq.symm.nonneg,one_div] using
          integral_mul_norm_le_Lp_mul_Lq hpq hX hY
  have hNormMono (v w : Ω → ℝ) (hv : AEStronglyMeasurable v μ)
      (hw : MemLp w (ENNReal.ofReal q) μ) (h : ∀ᵐ x ∂μ, ‖v x‖ ≤ w x) :
      lpNorm v (ENNReal.ofReal q) μ ≤ lpNorm w (ENNReal.ofReal q) μ := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono hw.eLpNorm_ne_top (eLpNorm_mono_ae_real hv h)
  let error := fun i => lpNorm (factor i-terminalFactor) (ENNReal.ofReal p) μ * lpNorm bound (ENNReal.ofReal q) μ +
    lpNorm terminalFactor (ENNReal.ofReal p) μ * lpNorm (densityError i) (ENNReal.ofReal q) μ
  have hLim : Tendsto error l (𝓝 0) := by
    simpa only [zero_mul,mul_zero,add_zero,error] using
      (hFacLim.mul tendsto_const_nhds).add (tendsto_const_nhds.mul hDenLim)
  have hWeak (i : ι) (x : E) (hFi : MemLp (factor i) (ENNReal.ofReal p) μ) : |(∫ w,factor i w*density i x w ∂μ)-
      (∫ w,terminalFactor w*terminalDensity x w ∂μ)| ≤ error i := by
    have hA : MemLp (density i x) (ENNReal.ofReal q) μ := hBound.mono' (hm i x) (hDen i x)
    have hB : MemLp (density i x-terminalDensity x) (ENNReal.ofReal q) μ :=
      (hError i).mono' ((hm i x).sub (hmT x)) (hDiff i x)
    have hAT : MemLp (terminalDensity x) (ENNReal.ofReal q) μ := by
      have h := hA.sub hB
      convert h using 1
      funext w
      simp only [Pi.sub_apply,sub_sub_cancel]
    let X := fun w => (factor i w-terminalFactor w)*density i x w
    let Y := fun w => terminalFactor w*(density i x w-terminalDensity x w)
    have hI : Integrable (fun w => factor i w*density i x w) μ :=
      hFi.integrable_mul hA
    have hIT : Integrable (fun w => terminalFactor w*terminalDensity x w) μ :=
      hTerminal.integrable_mul hAT
    have hX : Integrable X μ := (hFi.sub hTerminal).integrable_mul hA
    have hY : Integrable Y μ := hTerminal.integrable_mul hB
    have hEq : (∫ w,factor i w*density i x w ∂μ)-(∫ w,terminalFactor w*terminalDensity x w ∂μ) =
        (∫ w,X w ∂μ)+(∫ w,Y w ∂μ) := by
      rw [← integral_sub hI hIT,← integral_add hX hY]
      exact integral_congr_ae (ae_of_all _ (fun w => by dsimp only [X,Y]; ring))
    rw [hEq]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (holder (factor i-terminalFactor) (density i x) (hFi.sub hTerminal) hA).trans ?_
      exact mul_le_mul_of_nonneg_left (hNormMono _ _ (hm i x) hBound (hDen i x)) lpNorm_nonneg
    · refine (holder terminalFactor (density i x-terminalDensity x) hTerminal hB).trans ?_
      exact mul_le_mul_of_nonneg_left (hNormMono _ _ ((hm i x).sub (hmT x)) (hError i) (hDiff i x)) lpNorm_nonneg
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hLim.eventually (gt_mem_nhds hε),hFactor] with i hi hFi
  intro x
  rw [dist_comm,Real.dist_eq]
  exact (hWeak i x hFi).trans_lt hi

/-- The density on a strike band is a continuous function of the
Gaussian mean and strictly positive variance. -/
noncomputable def terminalSmileGaussianDensityChart (D : Set ℝ) :
    C(ℝ × {v : ℝ≥0 // 0 < v}, C(D,ℝ)) := by
  let P := ℝ × {v : ℝ≥0 // 0 < v}
  let G := fun z : P × D => gaussianPDFReal z.1.1 z.1.2.val z.2.val
  have hV : Continuous (fun z : P × D => (z.1.2.val : ℝ)) :=
    NNReal.continuous_coe.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  have hV₀ (z : P × D) : 0 < (z.1.2.val : ℝ) := NNReal.coe_pos.mpr z.1.2.2
  have hX : Continuous (fun z : P × D => z.2.val-z.1.1) :=
    (continuous_subtype_val.comp continuous_snd).sub (continuous_fst.comp continuous_fst)
  have hG : Continuous G := by
    change Continuous (fun z : P × D =>
      (Real.sqrt (2*Real.pi*(z.1.2.val : ℝ)))⁻¹ *
      Real.exp (-(z.2.val-z.1.1)^2/(2*(z.1.2.val : ℝ))))
    apply Continuous.mul
    · exact ((continuous_const.mul hV).sqrt).inv₀ (fun z =>
        (Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hV₀ z))).ne')
    · exact (((hX.pow 2).neg).div₀ (continuous_const.mul hV)
        (fun z => (mul_pos (by norm_num) (hV₀ z)).ne')).rexp
  exact ContinuousMap.curry ⟨G,hG⟩

/-- Gaussian densities converge uniformly on each compact strike band
when their means and positive variances converge. -/
theorem tendsto_terminalSmileGaussianDensityChart
    {ι : Type*} (l : Filter ι) (D : Set ℝ) [CompactSpace D]
    (a : ι → ℝ × {v : ℝ≥0 // 0 < v}) (a₀ : ℝ × {v : ℝ≥0 // 0 < v})
    (h : Tendsto a l (𝓝 a₀)) :
    TendstoUniformly (fun i (z : D) => gaussianPDFReal (a i).1 (a i).2.val z.val)
      (fun z : D => gaussianPDFReal a₀.1 a₀.2.val z.val) l := by
  have hC := (terminalSmileGaussianDensityChart D).continuous.continuousAt.tendsto.comp h
  exact (ContinuousMap.tendsto_iff_tendstoUniformly.mp hC)

/-- A lower bound on the conditional variance gives the same
deterministic density bound on every compact strike band. -/
theorem norm_terminalSmileGaussianDensityChart_le {D : Set ℝ} [CompactSpace D]
    (a : ℝ × {v : ℝ≥0 // 0 < v}) {q : ℝ} (hq : 0 < q) (h : q ≤ (a.2.val : ℝ)) :
    ‖terminalSmileGaussianDensityChart D a‖ ≤ (Real.sqrt (2*Real.pi*q))⁻¹ := by
  refine (ContinuousMap.norm_le _ (inv_nonneg.mpr (Real.sqrt_nonneg _))).2 (fun z => ?_)
  change ‖gaussianPDFReal a.1 a.2.val z.val‖ ≤ _
  have hV₀ : 0 < (a.2.val : ℝ) := hq.trans_le h
  rw [Real.norm_of_nonneg (gaussianPDFReal_pos _ _ _ a.2.2.ne').le,gaussianPDFReal_def]
  have hExp : Real.exp (-(z.val-a.1)^2/(2*(a.2.val : ℝ))) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hScale : Real.sqrt (2*Real.pi*q) ≤ Real.sqrt (2*Real.pi*(a.2.val : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by positivity))
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hExp).trans
    ((inv_le_inv₀ (by positivity) (by positivity)).2 hScale)

/-- Under the variance reserve moment, conditional Gaussian densities
may be averaged against a convergent factor occupation uniformly on a
compact strike band. -/
theorem tendstoUniformly_terminalSmile_integral_Gaussian_density
    {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : Filter ι) [l.IsCountablyGenerated]
    {p q : ℝ} (hpq : p.HolderConjugate q) (D : Set ℝ) [CompactSpace D]
    (param : ι → Ω → ℝ × {v : ℝ≥0 // 0 < v}) (terminal : Ω → ℝ × {v : ℝ≥0 // 0 < v})
    (hParam : ∀ i, Measurable (param i)) (hTerminal : Measurable terminal)
    (hLim : ∀ᵐ w ∂μ, Tendsto (fun i => param i w) l (𝓝 (terminal w)))
    (v₀ : Ω → ℝ) (hv₀ : ∀ w, 0 < v₀ w)
    (hv : ∀ i w, v₀ w ≤ ((param i w).2.val : ℝ)) (hvT : ∀ w, v₀ w ≤ ((terminal w).2.val : ℝ))
    (hDom : MemLp (fun w => (Real.sqrt (2*Real.pi*v₀ w))⁻¹) (ENNReal.ofReal q) μ)
    (factor : ι → Ω → ℝ) (terminalFactor : Ω → ℝ)
    (hFactor : ∀ᶠ i in l, MemLp (factor i) (ENNReal.ofReal p) μ)
    (hFT : MemLp terminalFactor (ENNReal.ofReal p) μ)
    (hFacLim : Tendsto (fun i => lpNorm (factor i-terminalFactor) (ENNReal.ofReal p) μ) l (𝓝 0)) :
    TendstoUniformly (fun i (z : D) => ∫ w,factor i w*
      gaussianPDFReal (param i w).1 (param i w).2.val z.val ∂μ)
      (fun (z : D) => ∫ w,terminalFactor w*gaussianPDFReal (terminal w).1 (terminal w).2.val z.val ∂μ) l := by
  let chart := terminalSmileGaussianDensityChart D
  let F := fun i w => chart (param i w)
  let G := fun w => chart (terminal w)
  let bound := fun w => (Real.sqrt (2*Real.pi*v₀ w))⁻¹
  let error := fun i w => ‖F i w-G w‖
  have hF (i : ι) : Measurable (F i) := chart.continuous.measurable.comp (hParam i)
  have hG : Measurable G := chart.continuous.measurable.comp hTerminal
  have hm (i : ι) : Measurable (error i) := ((hF i).sub hG).norm
  have hn (i : ι) (w : Ω) : ‖F i w‖ ≤ bound w :=
    norm_terminalSmileGaussianDensityChart_le (param i w) (hv₀ w) (hv i w)
  have hnT (w : Ω) : ‖G w‖ ≤ bound w := norm_terminalSmileGaussianDensityChart_le (terminal w) (hv₀ w) (hvT w)
  let twice := fun w => 2*bound w
  have hTwice : MemLp twice (ENNReal.ofReal q) μ := hDom.const_mul 2
  have hDom' (i : ι) (w : Ω) : ‖error i w‖ ≤ twice w := by
    rw [Real.norm_of_nonneg (norm_nonneg _),show twice w = bound w+bound w by dsimp only [twice]; ring]
    exact (norm_sub_le _ _).trans (add_le_add (hn i w) (hnT w))
  have hEL (i : ι) : MemLp (error i) (ENNReal.ofReal q) μ :=
    hTwice.mono' (hm i).aestronglyMeasurable (ae_of_all _ (hDom' i))
  have hq := hpq.symm.pos
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hTwiceI : Integrable (fun w => ‖twice w‖^q) μ :=
    (integrable_norm_rpow_iff hTwice.aestronglyMeasurable hq_ne ENNReal.ofReal_ne_top).mpr hTwice
      |> (fun h => by simpa only [ENNReal.toReal_ofReal hq.le] using h)
  have hIntegral : Tendsto (fun i => ∫ w,‖error i w‖^q ∂μ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (fun w => ‖twice w‖^q)
      (f := fun _ => (0 : ℝ))
      (F := fun i w => ‖error i w‖^q)
      (Eventually.of_forall (fun i => ((hm i).norm.pow_const q).aestronglyMeasurable))
      (Eventually.of_forall (fun i => ae_of_all _ (fun w => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) ((hDom' i w).trans (le_abs_self _)) hq.le)))
      hTwiceI (hLim.mono (fun w hw => by
        have hDiff : Tendsto (fun i => F i w-G w) l (𝓝 (0 : C(D,ℝ))) := by
          simpa only [sub_self,F,G,Function.comp_def] using (chart.continuous.continuousAt.tendsto.comp hw).sub
            (tendsto_const_nhds (x := G w))
        have hNorm : Tendsto (fun i => ‖error i w‖) l (𝓝 0) := by
          simpa only [error,norm_zero] using hDiff.norm.norm
        have hR := (Real.continuousAt_rpow_const 0 q (.inr hq.le)).tendsto.comp hNorm
        simpa only [Real.zero_rpow hq.ne',Function.comp_def] using hR))
    simpa only [integral_zero] using h
  have hELim : Tendsto (fun i => lpNorm (error i) (ENNReal.ofReal q) μ) l (𝓝 0) := by
    simp_rw [lpNorm_eq_integral_norm_rpow_toReal hq_ne ENNReal.ofReal_ne_top (hm _).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq.le]
    have h := (Real.continuousAt_rpow_const 0 q⁻¹ (.inr (inv_nonneg.mpr hq.le))).tendsto.comp hIntegral
    simpa only [Real.zero_rpow (inv_ne_zero hq.ne'),Function.comp_def] using h
  exact tendstoUniformly_integral_terminal_variance_density μ l hpq factor terminalFactor
    (fun i z w => F i w z) (fun z w => G w z) bound error hFactor hFT hDom hEL
    (fun i z => ((ContinuousMap.measurable_eval z).comp (hF i)).aestronglyMeasurable)
    (fun z => ((ContinuousMap.measurable_eval z).comp hG).aestronglyMeasurable)
    (fun i z => ae_of_all _ (fun w => ((F i w).norm_coe_le_norm z).trans (hn i w)))
    (fun i z => ae_of_all _ (fun w => (F i w-G w).norm_coe_le_norm z))
    hFacLim hELim

/-- The average occupation of a shrinking terminal window converges
in Lᵖ when its variance process converges in Lᵖ from the left. -/
theorem tendsto_lpNorm_terminal_occ_average_sub
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p T h₀ : ℝ} (hp : 1 ≤ p) (hh₀ : 0 < h₀) (V : ℝ → Ω → ℝ) (v : Ω → ℝ)
    (hm : Measurable (Function.uncurry V)) (hvm : Measurable v)
    (hJoint : Integrable (Function.uncurry V)
      ((volume.restrict (Ioc (T-h₀) T)).prod μ))
    (hSlices : ∀ t ∈ Icc (T-h₀) T, MemLp (fun w => V t w-v w) (ENNReal.ofReal p) μ)
    (hLim : Tendsto (fun t => lpNorm (fun w => V t w-v w) (ENNReal.ofReal p) μ)
      (𝓝[Set.Iic T] T) (𝓝 0))
    (hv : Integrable v μ) :
    (∀ᶠ h in 𝓝[Set.Ioi (0 : ℝ)] 0, MemLp (fun w => (∫ t in (T-h)..T,V t w)/h-v w) (ENNReal.ofReal p) μ) ∧
    Tendsto (fun h => lpNorm (fun w => (∫ t in (T-h)..T,V t w)/h-v w) (ENNReal.ofReal p) μ)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hpENN : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  let absDiff := fun t w => |V t w-v w|
  have hmD : Measurable (Function.uncurry absDiff) := by
    change Measurable (fun z : ℝ × Ω => |V z.1 z.2-v z.2|)
    simpa only [absDiff,Real.norm_eq_abs,Function.uncurry,Function.comp_def,Pi.sub_apply] using (hm.sub (hvm.comp measurable_snd)).norm
  have hHeight (h : ℝ) (hh : 0 < h) (hh₀' : h ≤ h₀) (M : ℝ) (hM : 0 ≤ M)
      (hMoment : ∀ t ∈ Ioc (T-h) T, lpNorm (fun w => V t w-v w) (ENNReal.ofReal p) μ ≤ M) :
      MemLp (fun w => (∫ t in (T-h)..T,V t w)/h-v w) (ENNReal.ofReal p) μ ∧
      lpNorm (fun w => (∫ t in (T-h)..T,V t w)/h-v w) (ENNReal.ofReal p) μ ≤ M := by
    let σ := volume.restrict (Ioc (T-h) T)
    have hEnds : T-h < T := sub_lt_self _ hh
    have hInc : Ioc (T-h) T ⊆ Ioc (T-h₀) T :=
      Ioc_subset_Ioc (sub_le_sub_left hh₀' _) le_rfl
    have hIn : Integrable (Function.uncurry V) (σ.prod μ) :=
      hJoint.mono_measure (Measure.prod_mono (Measure.restrict_mono hInc le_rfl) le_rfl)
    have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have hVal : Integrable (fun x : ℝ × Ω => v x.2) (σ.prod μ) := hv.comp_snd σ
    have hDI : Integrable (Function.uncurry absDiff) (σ.prod μ) := (hIn.sub hVal).abs
    have hSlice : ∀ᵐ t ∂σ, Integrable (fun w => (absDiff t w)^p) μ ∧
        (∫ w,(absDiff t w)^p ∂μ) ≤ M^p := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := T-h) (b := T))] with t ht
      have ht' : t ∈ Icc (T-h₀) T := Ioc_subset_Icc_self (hInc ht)
      have hLp := hSlices t ht'
      have hInt : Integrable (fun w => (absDiff t w)^p) μ := by
        have h := (integrable_norm_rpow_iff hLp.aestronglyMeasurable hpENN ENNReal.ofReal_ne_top).2 hLp
        simpa only [ENNReal.toReal_ofReal hp₀.le,Real.norm_eq_abs,absDiff] using h
      have hl := hMoment t ht
      rw [lpNorm_eq_integral_norm_rpow_toReal hpENN ENNReal.ofReal_ne_top hLp.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp₀.le] at hl
      change (∫ w,(absDiff t w)^p ∂μ)^p⁻¹ ≤ M at hl
      have hNN : 0 ≤ ∫ w,(absDiff t w)^p ∂μ :=
        integral_nonneg (fun w => Real.rpow_nonneg (abs_nonneg _) _)
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hNN _) hl hp₀.le
      rw [← Real.rpow_mul hNN,inv_mul_cancel₀ hp₀.ne',Real.rpow_one] at h
      exact ⟨hInt,h⟩
    let average := fun w => (∫ t in (T-h)..T,absDiff t w)/h
    have hJ := DufetelleMath.Probability.integral_rpow_interval_average_le μ hEnds absDiff hmD
      (fun _ _ => abs_nonneg _) hDI hp hSlice
    have hlen : T-(T-h) = h := by ring
    rw [hlen] at hJ
    have hAm : Measurable average := by
      simp_rw [average,intervalIntegral.integral_of_le hEnds.le]
      exact (hmD.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable.div_const _
    have hA₀ w : 0 ≤ average w := div_nonneg
      (intervalIntegral.integral_nonneg_of_forall hEnds.le (fun t => abs_nonneg _)) hh.le
    have hALp : MemLp average (ENNReal.ofReal p) μ := by
      apply (integrable_norm_rpow_iff hAm.aestronglyMeasurable hpENN ENNReal.ofReal_ne_top).1
      simpa only [ENNReal.toReal_ofReal hp₀.le,Real.norm_of_nonneg (hA₀ _)] using hJ.1
    have hAL : lpNorm average (ENNReal.ofReal p) μ ≤ M := by
      rw [lpNorm_eq_integral_norm_rpow_toReal hpENN ENNReal.ofReal_ne_top hAm.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp₀.le]
      simp_rw [Real.norm_of_nonneg (hA₀ _)]
      refine (Real.rpow_le_rpow (integral_nonneg (fun w => Real.rpow_nonneg (hA₀ w) _)) hJ.2 (by positivity)).trans_eq ?_
      rw [← Real.rpow_mul hM,mul_inv_cancel₀ hp₀.ne',Real.rpow_one]
    let Z := fun w => (∫ t in (T-h)..T,V t w)/h-v w
    have hZm : Measurable Z := by
      simp_rw [Z,intervalIntegral.integral_of_le hEnds.le]
      exact ((hm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable.div_const _).sub hvm
    have hZI : ∀ᵐ w ∂μ, ‖Z w‖ ≤ average w := by
      have hPath := (integrable_prod_iff' hIn.aestronglyMeasurable).1 hIn
      filter_upwards [hPath.1] with w hw
      have hPath : IntervalIntegrable (fun t => V t w) volume (T-h) T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hEnds.le).2 hw
      have hDiff : (∫ t in (T-h)..T,V t w-v w) = (∫ t in (T-h)..T,V t w)-h*v w := by
        rw [intervalIntegral.integral_sub hPath intervalIntegrable_const,intervalIntegral.integral_const,
          hlen,smul_eq_mul]
      have hZ : Z w = (∫ t in (T-h)..T,V t w-v w)/h := by
        rw [hDiff]
        dsimp only [Z]
        field_simp
      rw [hZ,Real.norm_eq_abs,abs_div,abs_of_pos hh]
      exact div_le_div_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs hEnds.le) hh.le
    have hLpNorm : lpNorm Z (ENNReal.ofReal p) μ ≤ lpNorm average (ENNReal.ofReal p) μ := by
      rw [← toReal_eLpNorm,← toReal_eLpNorm]
      exact ENNReal.toReal_mono hALp.eLpNorm_ne_top (eLpNorm_mono_ae_real hZm.aestronglyMeasurable hZI)
    exact ⟨hALp.mono' hZm.aestronglyMeasurable hZI,hLpNorm.trans hAL⟩
  have hEvent (ε : ℝ) (hε : 0 < ε) : ∀ᶠ h in 𝓝[Set.Ioi (0 : ℝ)] 0,
      MemLp (fun w => (∫ t in (T-h)..T,V t w)/h-v w) (ENNReal.ofReal p) μ ∧
      lpNorm (fun w => (∫ t in (T-h)..T,V t w)/h-v w) (ENNReal.ofReal p) μ ≤ ε/2 := by
    have htε := hLim.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))
    obtain ⟨δ,hδ₀,hδ⟩ := Metric.mem_nhdsWithin_iff.mp htε
    have hnear : ∀ᶠ h in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < h ∧ h < min h₀ δ := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hh₀ hδ₀))]
        with h hh hδ
      exact ⟨hh,hδ⟩
    filter_upwards [hnear] with h hh
    obtain ⟨hh,hhB⟩ := hh
    refine hHeight h hh (hhB.trans_le (min_le_left _ _)).le (ε/2) (by positivity) (fun t ht => ?_)
    have hm : t ∈ Metric.ball T δ ∩ Iic T := by
      refine ⟨?_,ht.2⟩
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
      have hhδ := hhB.trans_le (min_le_right _ _)
      linarith [ht.1]
    exact (hδ hm).le
  refine ⟨(hEvent 1 one_pos).mono (fun _ h => h.1),tendsto_order.2 ⟨?_,?_⟩⟩
  · intro a ha
    exact Eventually.of_forall (fun _ => ha.trans_le lpNorm_nonneg)
  · intro ε hε
    exact (hEvent ε hε).mono (fun _ h => h.2.trans_lt (by linarith))

/-- Dividing the variance-weighted terminal density by the positive
marginal density gives a version of conditional variance given the
terminal log strike. The weighted law is expressed on Borel sets. -/
theorem ae_condExp_terminal_variance_of_weighted_density
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X v : Ω → ℝ) (hX : Measurable X) (hv : Integrable v μ)
    (p : ℝ → ℝ≥0) (a : ℝ → ℝ) (hp : Measurable p) (ha : Measurable a)
    (hp₀ : ∀ x, 0 < p x) (haI : Integrable a volume)
    (hLaw : μ.map X = volume.withDensity (fun x => (p x : ℝ≥0∞)))
    (hWeighted : ∀ s, MeasurableSet s → (∫ w in X ⁻¹' s,v w ∂μ) = ∫ x in s,a x) :
    (fun w => a (X w)/(p (X w) : ℝ)) =ᵐ[μ] μ[v | (inferInstance : MeasurableSpace ℝ).comap X] := by
  let g := fun x => a x/(p x : ℝ)
  have hg : Measurable g := ha.div (measurable_coe_nnreal_real.comp hp)
  have he x : p x • g x = a x := by
    have h p₀ : p p₀ ≠ 0 := (hp₀ p₀).ne'
    change (p x : ℝ)*(a x/(p x : ℝ)) = a x
    exact mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 (h x))
  have hI : Integrable g (μ.map X) := by
    rw [hLaw,integrable_withDensity_iff_integrable_smul hp]
    simpa only [he] using haI
  have hgX : Integrable (g ∘ X) μ := hI.comp_measurable hX
  have hm : (inferInstance : MeasurableSpace ℝ).comap X ≤ (inferInstance : MeasurableSpace Ω) := hX.comap_le
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hv (fun _ _ _ => hgX.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    rw [← setIntegral_map ht hg.aestronglyMeasurable hX.aemeasurable,hLaw,
      setIntegral_withDensity_eq_setIntegral_smul hp g ht,hWeighted t ht]
    simp only [he]
  · have hX' : @Measurable Ω ℝ ((inferInstance : MeasurableSpace ℝ).comap X) inferInstance X :=
      Measurable.of_comap_le le_rfl
    exact (hg.comp hX').aestronglyMeasurable

/-- The average terminal variance times the conditional Gaussian density
converges uniformly on the compact strike band to the terminal
variance-weighted density. -/
theorem tendstoUniformly_terminalSmile_variance_weighted_density
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p q T h₀ : ℝ} (hpq : p.HolderConjugate q) (hh₀ : 0 < h₀) (D : Set ℝ) [CompactSpace D]
    (param : ℝ → Ω → ℝ × {v : ℝ≥0 // 0 < v}) (terminal : Ω → ℝ × {v : ℝ≥0 // 0 < v})
    (hParam : ∀ h, Measurable (param h)) (hTerminal : Measurable terminal)
    (hLim : ∀ᵐ w ∂μ, Tendsto (fun h => param h w) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (terminal w)))
    (v₀ : Ω → ℝ) (hv₀ : ∀ w, 0 < v₀ w)
    (hv : ∀ h w, v₀ w ≤ ((param h w).2.val : ℝ)) (hvT : ∀ w, v₀ w ≤ ((terminal w).2.val : ℝ))
    (hDom : MemLp (fun w => (Real.sqrt (2*Real.pi*v₀ w))⁻¹) (ENNReal.ofReal q) μ)
    (V : ℝ → Ω → ℝ) (v : Ω → ℝ) (hm : Measurable (Function.uncurry V)) (hvm : Measurable v)
    (hJoint : Integrable (Function.uncurry V) ((volume.restrict (Ioc (T-h₀) T)).prod μ))
    (hSlices : ∀ t ∈ Icc (T-h₀) T, MemLp (fun w => V t w-v w) (ENNReal.ofReal p) μ)
    (hFacLim : Tendsto (fun t => lpNorm (fun w => V t w-v w) (ENNReal.ofReal p) μ) (𝓝[Iic T] T) (𝓝 0))
    (hFT : MemLp v (ENNReal.ofReal p) μ) :
    TendstoUniformly (fun h (z : D) => ∫ w,((∫ t in (T-h)..T,V t w)/h)*
      gaussianPDFReal (param h w).1 (param h w).2.val z.val ∂μ)
      (fun (z : D) => ∫ w,v w*gaussianPDFReal (terminal w).1 (terminal w).2.val z.val ∂μ)
      (𝓝[Ioi (0 : ℝ)] 0) := by
  have hp : 1 ≤ p := hpq.lt.le
  have hI : Integrable v μ := hFT.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  obtain ⟨hAvg,hAvgLim⟩ :=
    tendsto_lpNorm_terminal_occ_average_sub μ hp hh₀ V v hm hvm hJoint hSlices hFacLim hI
  let average := fun h w => (∫ t in (T-h)..T,V t w)/h
  have hAvg' : ∀ᶠ h in 𝓝[Ioi (0 : ℝ)] 0, MemLp (average h) (ENNReal.ofReal p) μ := by
    filter_upwards [hAvg] with h hh
    have q := hh.add hFT
    convert q using 1
    funext w
    change average h w = average h w-v w+v w
    rw [sub_add_cancel]
  exact tendstoUniformly_terminalSmile_integral_Gaussian_density μ (𝓝[Ioi (0 : ℝ)] 0) hpq D
    param terminal hParam hTerminal hLim v₀ hv₀ hv hvT hDom average v hAvg' hFT hAvgLim

end DufetelleMath.MathematicalFinance
