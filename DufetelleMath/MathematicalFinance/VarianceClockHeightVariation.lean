/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.DissipativeLampertiLinearVariation
import DufetelleMath.MathematicalFinance.VarianceClockItoNoise
import LSV.LocalizedItoScalarMultiplication

/-! Linear, measurable Lamperti height variations on a common Itô driver. -/

open LSV MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The primitive anchored at zero is a bounded linear map on the
space of continuous paths over a nonnegative time band. -/
noncomputable def timePrimitiveContinuousMap {T : ℝ} (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) T, ℝ) →L[ℝ] C(Icc (0 : ℝ) T, ℝ) := by
  let i := projIcc 0 T hT
  let integral (f : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t => ∫ r in (0 : ℝ)..(t : ℝ), f (i r),
      (intervalIntegral.continuous_primitive
        (fun a b => (f.continuous.comp continuous_projIcc).intervalIntegrable a b) 0).comp
        continuous_subtype_val⟩
  let L : C(Icc (0 : ℝ) T, ℝ) →ₗ[ℝ] C(Icc (0 : ℝ) T, ℝ) :=
    { toFun := integral
      map_add' := fun f g => by
        ext t
        exact intervalIntegral.integral_add
          ((f.continuous.comp continuous_projIcc).intervalIntegrable 0 t.val)
          ((g.continuous.comp continuous_projIcc).intervalIntegrable 0 t.val)
      map_smul' := fun c f => by
        ext t
        exact intervalIntegral.integral_const_mul c _ }
  apply L.mkContinuous T
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg f))).mpr
  intro t
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t.val)
    (f := fun r => f (i r)) (C := ‖f‖) (fun r _ => f.norm_coe_le_norm (i r))
  rw [sub_zero,abs_of_nonneg t.2.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left t.2.2 (norm_nonneg f)) |>.trans_eq (mul_comm _ _)

/-- Evaluate the continuous-path primitive by the interval integral. -/
theorem timePrimitiveContinuousMap_apply {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) :
    timePrimitiveContinuousMap hT f t = ∫ r in (0 : ℝ)..(t : ℝ), f (projIcc 0 T hT r) := rfl

/-- The continuous solution to the linear damped Volterra equation is
jointly continuous in the damping and its additive forcing. -/
theorem exists_continuous_dampedVolterra_path {T : ℝ} (hT : 0 ≤ T) :
    let P := C(Icc (0 : ℝ) T, ℝ)
    ∃ solve : P × P → P, Continuous solve ∧
      (∀ p t, solve p t = p.2 t-∫ r in (0 : ℝ)..(t : ℝ),
        p.1 (projIcc 0 T hT r)*solve p (projIcc 0 T hT r)) ∧
      ∀ A j k (c : ℝ), solve (A,j-c • k) = solve (A,j)-c • solve (A,k) := by
  intro P
  let i := projIcc 0 T hT
  have hI : Continuous i := continuous_projIcc
  have hExist (p : P × P) := by
    let A := fun r => p.1 (i r)
    let drift := fun r z => -(A r*z)
    have hA : Continuous A := p.1.continuous.comp hI
    have hC : Continuous (Function.uncurry drift) := ((hA.comp continuous_fst).mul continuous_snd).neg
    have hLip (r : ℝ) (_ : r ∈ Icc 0 T) (x y : ℝ) : |drift r x-drift r y| ≤ ‖p.1‖*|x-y| := by
      rw [show drift r x-drift r y = -(A r*(x-y)) by dsimp only [drift]; ring,abs_neg,abs_mul]
      exact mul_le_mul_of_nonneg_right (p.1.norm_coe_le_norm _) (abs_nonneg _)
    exact existsUnique_continuous_lampertiIntegralFlow hT (norm_nonneg p.1) p.2 drift hC hLip
  choose solve hSol hUni using hExist
  have hEq (p : P × P) (t : Icc (0 : ℝ) T) :
      solve p t = p.2 t-∫ r in (0 : ℝ)..(t : ℝ), p.1 (i r)*solve p (i r) := by
    rw [hSol p t]
    change p.2 t+(∫ r in (0 : ℝ)..(t : ℝ), -(p.1 (i r)*solve p (i r))) = _
    rw [intervalIntegral.integral_neg,sub_eq_add_neg]
  let prim := timePrimitiveContinuousMap hT
  let expP (f : P) : P := (⟨Real.exp,Real.continuous_exp⟩ : C(ℝ,ℝ)).comp f
  have hExpP : Continuous expP := by
    exact ContinuousMap.continuous_postcomp _
  have hFormula (p : P × P) :
      solve p = p.2 - expP (-(prim p.1))*prim (expP (prim p.1)*p.1*p.2) := by
    ext t
    let A := fun r => p.1 (i r)
    let J := fun r => p.2 (i r)
    let D := fun r => solve p (i r)
    have hA : Continuous A := p.1.continuous.comp hI
    have hJ : Continuous J := p.2.continuous.comp hI
    have hD : Continuous D := (solve p).continuous.comp hI
    have ht (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t.val) : projIcc 0 T hT s = ⟨s,hs.1,hs.2.trans t.2.2⟩ :=
      projIcc_of_mem hT ⟨hs.1,hs.2.trans t.2.2⟩
    have h' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t.val) :
        D s = J s-∫ r in (0 : ℝ)..s, A r*D r := by
      have h := hEq p (i s)
      rw [show (i s : ℝ) = s from congrArg Subtype.val (ht s hs)] at h
      exact h
    have hSolt := Analysis.dampedVolterra_response_eq_on hA hJ hD t.2.1 h'
    have ht' : i t.val = t := projIcc_val hT t
    have hKernel (s : ℝ) (hs : s ∈ [[(0 : ℝ),t.val]]) :
        A s*Real.exp (-(∫ r in s..t.val,A r))*J s =
          Real.exp (-(prim p.1 t)) * (Real.exp (prim p.1 (i s))*p.1 (i s)*p.2 (i s)) := by
      rw [uIcc_of_le t.2.1] at hs
      have hprim : prim p.1 (i s) = ∫ r in (0 : ℝ)..s,A r := by
        change timePrimitiveContinuousMap hT p.1 (i s) = _
        rw [timePrimitiveContinuousMap_apply,show (i s : ℝ) = s from congrArg Subtype.val (ht s hs)]
      have hprimt : prim p.1 t = ∫ r in (0 : ℝ)..(t : ℝ),A r := timePrimitiveContinuousMap_apply hT p.1 t
      have hInt := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hA.intervalIntegrable 0 s) (hA.intervalIntegrable s t.val)
      have hArg : -(∫ r in s..t.val,A r) = -(prim p.1 t)+prim p.1 (i s) := by
        rw [hprimt,hprim]
        linarith only [hInt]
      rw [hArg,Real.exp_add]
      dsimp only [A,J]
      ring
    rw [intervalIntegral.integral_congr hKernel,intervalIntegral.integral_const_mul] at hSolt
    change solve p t = p.2 t - Real.exp (-(prim p.1 t)) * prim (expP (prim p.1)*p.1*p.2) t
    rw [show prim (expP (prim p.1)*p.1*p.2) t = ∫ r in (0 : ℝ)..(t : ℝ),
        Real.exp (prim p.1 (i r))*p.1 (i r)*p.2 (i r) from rfl]
    simpa only [D,J,ht'] using hSolt
  have hC : Continuous (fun p : P × P =>
      p.2 - expP (-(prim p.1))*prim (expP (prim p.1)*p.1*p.2)) :=
    continuous_snd.sub ((hExpP.comp ((prim.continuous.comp continuous_fst).neg)).mul
      (prim.continuous.comp (((hExpP.comp (prim.continuous.comp continuous_fst)).mul continuous_fst).mul
        continuous_snd)))
  rw [← funext hFormula] at hC
  refine ⟨solve,hC,hEq,?_⟩
  intro A j k c
  rw [hFormula (A,j-c • k),hFormula (A,j),hFormula (A,k)]
  let L := expP (-(prim A))
  let D := expP (prim A)*A
  change j-c • k-L*prim (D*(j-c • k)) = (j-L*prim (D*j))-c • (k-L*prim (D*k))
  rw [mul_sub,mul_smul_comm,map_sub,map_smul,mul_sub,mul_smul_comm,smul_sub]
  abel

/-- The first height variation has a continuous, measurable path
representation for measurable common-noise, factor and base paths. -/
theorem exists_varianceClock_measurable_heightVariation
    {T : ℝ} (hT : 0 ≤ T) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : C(Icc (0 : ℝ) T, ℝ)) (V X : Ω → C(Icc (0 : ℝ) T, ℝ))
    (hVm : Measurable V) (hXm : Measurable X)
    (J : C(Icc (0 : ℝ) T, ℝ) → Ω → C(Icc (0 : ℝ) T, ℝ)) (hJm : ∀ k, Measurable (J k))
    (hJLinear : ∀ k l (c : ℝ), J (k-c • l) =ᵐ[μ] fun ω => J k ω-c • J l ω)
    {a a' : ℝ → ℝ} (ha : Continuous a) (ha' : Continuous a') :
    let P := C(Icc (0 : ℝ) T, ℝ)
    ∃ response : P → Ω → P, (∀ k, Measurable (response k)) ∧
      (∀ k ω t, response k ω t = J k ω t - ∫ r in (0 : ℝ)..(t : ℝ),
        let s := projIcc 0 T hT r
        (u s)^2*V ω s*a' (X ω s)*response k ω s+2*u s*k s*V ω s*a (X ω s)) ∧
      ∀ k l (c : ℝ), response (k-c • l) =ᵐ[μ] fun ω => response k ω-c • response l ω := by
  intro P
  obtain ⟨solve,hSolve,hEq,hSolveLinear⟩ := exists_continuous_dampedVolterra_path hT
  let prim := timePrimitiveContinuousMap hT
  let A (ω : Ω) : P := u^2*V ω*(⟨a',ha'⟩ : C(ℝ,ℝ)).comp (X ω)
  let B (k : P) (ω : Ω) : P := (2*u*k)*V ω*(⟨a,ha⟩ : C(ℝ,ℝ)).comp (X ω)
  let source (k : P) (ω : Ω) : P := J k ω-prim (B k ω)
  have hA (ω : Ω) (t : Icc (0 : ℝ) T) : A ω t = (u t)^2*V ω t*a' (X ω t) := rfl
  have hB (k : P) (ω : Ω) (t : Icc (0 : ℝ) T) : B k ω t = 2*u t*k t*V ω t*a (X ω t) := rfl
  have hAm : Measurable A := ContinuousMap.measurable_iff_eval.mpr (fun t => by
    simp only [hA]
    exact (measurable_const.mul ((ContinuousMap.measurable_eval t).comp hVm)).mul
      (ha'.measurable.comp ((ContinuousMap.measurable_eval t).comp hXm)))
  have hBm (k : P) : Measurable (B k) := ContinuousMap.measurable_iff_eval.mpr (fun t => by
    simp only [hB]
    exact (measurable_const.mul ((ContinuousMap.measurable_eval t).comp hVm)).mul
      (ha.measurable.comp ((ContinuousMap.measurable_eval t).comp hXm)))
  have hm (k : P) : Measurable (source k) := (hJm k).sub (prim.continuous.measurable.comp (hBm k))
  refine ⟨fun k ω => solve (A ω,source k ω),fun k => hSolve.measurable.comp (hAm.prodMk (hm k)),?_,?_⟩
  · intro k ω t
    have H := hEq (A ω,source k ω) t
    let i := projIcc 0 T hT
    let R := solve (A ω,source k ω)
    change R t = J k ω t - prim (B k ω) t - ∫ r in (0 : ℝ)..(t : ℝ), A ω (i r)*R (i r) at H
    rw [H,sub_sub,show prim (B k ω) t = ∫ r in (0 : ℝ)..(t : ℝ),B k ω (i r) from rfl]
    have hBi : IntervalIntegrable (fun r => B k ω (i r)) volume 0 t.val :=
      ((B k ω).continuous.comp continuous_projIcc).intervalIntegrable 0 t.val
    have hAi : IntervalIntegrable (fun r => A ω (i r)*R (i r)) volume 0 t.val :=
      (((A ω).continuous.comp continuous_projIcc).mul (R.continuous.comp continuous_projIcc)).intervalIntegrable 0 t.val
    rw [← intervalIntegral.integral_add hBi hAi]
    congr 1
    exact intervalIntegral.integral_congr (fun r _ => by dsimp only [R,i]; rw [hA,hB,add_comm])
  · intro k l c
    filter_upwards [hJLinear k l c] with ω hJω
    have hBL : B (k-c • l) ω = B k ω-c • B l ω := by
      ext t
      change (B (k-c • l) ω) t = (B k ω) t-c*(B l ω) t
      have hAt : (k-c • l) t = k t-c*l t := rfl
      simp only [hB,hAt]
      ring
    have hSource : source (k-c • l) ω = source k ω-c • source l ω := by
      dsimp only [source]
      rw [hJω,hBL,map_sub,map_smul,smul_sub]
      abel
    change solve (A ω,source (k-c • l) ω) = solve (A ω,source k ω)-c • solve (A ω,source l ω)
    rw [hSource,hSolveLinear]

/-- Continuous Itô noises driven by the same autonomous factor respect
subtraction and scalar multiplication as identities of whole paths almost surely. -/
theorem varianceClock_Ito_noise_linearCombination_ae
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.val) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (V : Icc (0 : ℝ) d.T → Ω → ℝ)
    (J : C(Icc (0 : ℝ) d.T, ℝ) → Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hJ : ∀ u, d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V t ω))) (fun t ω => J u ω t))
    (u v : C(Icc (0 : ℝ) d.T, ℝ)) (c : ℝ) :
    J (u-c • v) =ᵐ[μ] fun ω => J u ω-c • J v ω := by
  let E := fun (u : C(Icc (0 : ℝ) d.T, ℝ)) =>
    d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V t ω))
  have he : (fun s ω => E u s ω-c*E v s ω) = E (u-c • v) := by
    funext s ω
    dsimp only [E,OriginalLSVCoefficientValues.progressiveRealExtension]
    rw [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,sub_mul,mul_assoc]
  have hComb := (hJ u).sub ((hJ v).const_mul c) hW₂
  change d.IsFiniteEnergyItoIntegral hT.le μ ℱ W (fun s ω => E u s ω-c*E v s ω)
    (fun t ω => (J u ω-c • J v ω) t) at hComb
  rw [he] at hComb
  refine ((hJ (u-c • v)).unique_continuous (hT := hT) hComb hW hWsq hW₂
    (ae_of_all _ (fun ω => (J (u-c • v) ω).continuous))
    (ae_of_all _ (fun ω => (J u ω-c • J v ω).continuous))).mono ?_
  intro ω h
  ext t
  exact h t

end DufetelleMath.MathematicalFinance
