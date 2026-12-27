/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockTransformedFlow

/-! The causal square-norm bound for paths obtained by inverting Lamperti. -/

open LSV MeasureTheory ProbabilityTheory Set
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A uniform square moment at each time suffices for the factor
occupation budget in the causal coupling bound. -/
theorem varianceClock_factor_occupation_L2_of_progressive
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (V : Icc (0 : ℝ) d.T → Ω → ℝ) (hVp : IsStronglyProgressive ℱ V)
    {v₂ : ℝ} (hv : 0 ≤ v₂) (hV₂ : ∀ t, Integrable (fun ω => (V t ω)^2) μ)
    (hMoment : ∀ t, (∫ ω, (V t ω)^2 ∂μ) ≤ v₂^2)
    (t : Icc (0 : ℝ) d.T) :
    let Q := fun ω => Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),
      (V (scalarTimeClamp d.T hT.le s) ω)^2)
    MemLp Q 2 μ ∧ lpNorm Q 2 μ ≤ Real.sqrt (t : ℝ)*v₂ := by
  let ν := volume.restrict (Ioc (0 : ℝ) t.1)
  let _ : IsFiniteMeasure ν := by
    constructor
    simp [ν,Real.volume_Ioc]
  let f := fun p : ℝ × Ω => (V (scalarTimeClamp d.T hT.le p.1) p.2)^2
  have hf : Measurable f :=
    (d.progressiveRealExtension_measurable hT.le ℱ V hVp).pow_const 2
  have hI : Integrable f (ν.prod μ) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun s => hV₂ (scalarTimeClamp d.T hT.le s)), ?_⟩
    apply (integrable_const (v₂^2)).mono' (hf.norm.aestronglyMeasurable (μ := ν.prod μ)).integral_prod_right'
    apply ae_of_all _
    intro s
    have hn : ∀ ω, ‖f (s,ω)‖ = f (s,ω) :=
      fun ω => Real.norm_of_nonneg (sq_nonneg _)
    have h₀ : 0 ≤ ∫ ω, f (s,ω) ∂μ := integral_nonneg (fun ω => sq_nonneg _)
    simp only [hn,Real.norm_of_nonneg h₀]
    exact hMoment (scalarTimeClamp d.T hT.le s)
  exact varianceClock_factor_occupation_L2 t.2.1 hv hI (fun s _ => hMoment _)

/-- The deterministic comparison for paths with a common factor and
initial point holds in the stopped supremum norm, also after a
Lipschitz change of coordinate. -/
theorem norm_varianceClock_path_coupling_le
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    (u v V X Z J K : C(Icc (0 : ℝ) d.T, ℝ))
    (hV₀ : ∀ t, 0 ≤ V t)
    {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z)
    (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    (G : C(ℝ,ℝ)) {hPlus upper bound : ℝ}
    (hh : 0 ≤ hPlus) (hu : 0 ≤ upper) (hb : 0 ≤ bound)
    (hG : ∀ x y, |G x-G y| ≤ hPlus*|x-y|)
    (hRange : ∀ s, 0 ≤ u s ∧ u s ≤ upper ∧ 0 ≤ v s ∧ v s ≤ upper)
    (hBound : ∀ z, |a z| ≤ bound) (z₀ : ℝ)
    (hEqX : ∀ t, X t = z₀+J t-∫ s in (0 : ℝ)..(t : ℝ),
      (u (scalarTimeClamp d.T hT.le s))^2 * V (scalarTimeClamp d.T hT.le s) *
        a (X (scalarTimeClamp d.T hT.le s)))
    (hEqZ : ∀ t, Z t = z₀+K t-∫ s in (0 : ℝ)..(t : ℝ),
      (v (scalarTimeClamp d.T hT.le s))^2 * V (scalarTimeClamp d.T hT.le s) *
        a (Z (scalarTimeClamp d.T hT.le s)))
    (t : Icc (0 : ℝ) d.T) :
    let cl := scalarTimeClamp d.T hT.le
    let Q := Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (V (cl s))^2)
    let N := ‖scalarStoppedPath t (J-K)‖
    let E := ∫ s in (0 : ℝ)..(t : ℝ), (u (cl s)-v (cl s))^2
    ‖scalarStoppedPath t (G.comp X-G.comp Z)‖ ≤
      2*hPlus*(N+2*upper*bound*Real.sqrt E*Q) := by
  intro cl Q N E
  have hQ₀ : 0 ≤ Q := Real.sqrt_nonneg _
  have hN₀ : 0 ≤ N := norm_nonneg _
  let x := fun s => X (cl s)
  let z := fun s => Z (cl s)
  let j := fun s => z₀+J (cl s)
  let k := fun s => z₀+K (cl s)
  have hEqx (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
      x s = j s-∫ r in (0 : ℝ)..s, (u (cl r))^2*V (cl r)*a (x r) := by
    have hr : (cl s).1 = s := scalarTimeClamp_value _ _ _ ⟨hs.1,hs.2.trans t.2.2⟩
    simpa only [x,j,hr] using hEqX (cl s)
  have hEqz (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
      z s = k s-∫ r in (0 : ℝ)..s, (v (cl r))^2*V (cl r)*a (z r) := by
    have hr : (cl s).1 = s := scalarTimeClamp_value _ _ _ ⟨hs.1,hs.2.trans t.2.2⟩
    simpa only [z,k,hr] using hEqZ (cl s)
  have hSource (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) : |j s-k s| ≤ N := by
    have hr : cl s ≤ t := by
      change (cl s).1 ≤ t.1
      rw [scalarTimeClamp_value _ _ _ ⟨hs.1,hs.2.trans t.2.2⟩]
      exact hs.2
    have h := (scalarStoppedPath t (J-K)).norm_coe_le_norm (cl s)
    simpa only [j,k,add_sub_add_left_eq_sub,scalarStoppedPath_apply,min_eq_left hr,
      ContinuousMap.sub_apply,Real.norm_eq_abs,N] using h
  have hLocal := abs_varianceClock_coupling_le_on (u.continuous.comp cl.continuous)
    (v.continuous.comp cl.continuous) (V.continuous.comp cl.continuous) hDa hCa'
    (X.continuous.comp cl.continuous) (Z.continuous.comp cl.continuous)
    (continuous_const.add (J.continuous.comp cl.continuous))
    (continuous_const.add (K.continuous.comp cl.continuous))
    hSign (fun r => hV₀ (cl r)) t.2.1 hEqx hEqz (fun s _ => hRange (cl s)) hBound hSource
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  let r := min s t
  have hr : r.1 ∈ Icc 0 (t : ℝ) := ⟨r.2.1,min_le_right s t⟩
  have hClamp : cl r.1 = r := Subtype.ext (scalarTimeClamp_value _ _ _ r.2)
  have hStep : |X r-Z r| ≤ 2*(N+2*upper*bound*Real.sqrt E*Q) := by
    simpa only [Function.comp_apply,hClamp,E,Q] using hLocal r.1 hr
  simp only [scalarStoppedPath_apply,ContinuousMap.sub_apply,ContinuousMap.comp_apply,Real.norm_eq_abs]
  calc
    _ ≤ hPlus*|X r-Z r| := hG _ _
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hStep hh using 1; ring

/-- For a common factor and driver, the two continuous transformed
paths satisfy (50.1) after applying the same Lipschitz inverse
coordinate. The estimate controls the supremum up to each time. -/
theorem varianceClock_transformed_coupling_L2
    {d : OriginalLSVCoefficientValues} (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (u v : C(Icc (0 : ℝ) d.T, ℝ)) (V : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t))
    (hV₀ : ∀ ω t, 0 ≤ V ω t) (hV : ∀ t, Integrable (fun ω => V ω t) μ)
    {m v₂ : ℝ} (hm : 0 ≤ m) (hv₂ : 0 ≤ v₂)
    (hMean : ∀ t, (∫ ω, V ω t ∂μ) ≤ m)
    (hV₂ : ∀ t, Integrable (fun ω => (V ω t)^2) μ)
    (hMoment : ∀ t, (∫ ω, (V ω t)^2 ∂μ) ≤ v₂^2)
    (J K X Z : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hJm : Measurable J) (hKm : Measurable K) (hXm : Measurable X) (hZm : Measurable Z)
    (hJM : Martingale (fun t ω => J ω t) ℱ μ) (hKM : Martingale (fun t ω => K ω t) ℱ μ)
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J ω t))
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le (fun t ω => v t*Real.sqrt (V ω t))) (fun t ω => K ω t))
    {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z)
    (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    (G : C(ℝ,ℝ)) {hPlus upper bound : ℝ}
    (hh : 0 ≤ hPlus) (hu : 0 ≤ upper) (hb : 0 ≤ bound)
    (hG : ∀ x y, |G x-G y| ≤ hPlus*|x-y|)
    (hRange : ∀ s, 0 ≤ u s ∧ u s ≤ upper ∧ 0 ≤ v s ∧ v s ≤ upper)
    (hBound : ∀ z, |a z| ≤ bound)
    (z₀ : Ω → ℝ)
    (hEqX : ∀ ω t, X ω t = z₀ ω+J ω t-∫ s in (0 : ℝ)..(t : ℝ),
      (u (scalarTimeClamp d.T hT.le s))^2 * V ω (scalarTimeClamp d.T hT.le s) *
        a (X ω (scalarTimeClamp d.T hT.le s)))
    (hEqZ : ∀ ω t, Z ω t = z₀ ω+K ω t-∫ s in (0 : ℝ)..(t : ℝ),
      (v (scalarTimeClamp d.T hT.le s))^2 * V ω (scalarTimeClamp d.T hT.le s) *
        a (Z ω (scalarTimeClamp d.T hT.le s)))
    (t : Icc (0 : ℝ) d.T) :
    let D := fun ω => ‖scalarStoppedPath t (G.comp (X ω)-G.comp (Z ω))‖
    MemLp D 2 μ ∧ lpNorm D 2 μ ≤
      2*hPlus*(2*Real.sqrt m+2*upper*bound*v₂*Real.sqrt (t : ℝ))*
        Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ),
          (u (scalarTimeClamp d.T hT.le s)-v (scalarTimeClamp d.T hT.le s))^2) := by
  intro D
  let cl := scalarTimeClamp d.T hT.le
  let Q := fun ω => Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), (V ω (cl s))^2)
  let N := fun ω => ‖scalarStoppedPath t (J ω-K ω)‖
  let E := ∫ s in (0 : ℝ)..(t : ℝ), (u (cl s)-v (cl s))^2
  have hVP := hVa.isStronglyProgressive_of_continuous (fun ω => (V ω).continuous)
  obtain ⟨hN,hNoise⟩ := varianceClock_Ito_noise_difference_maximal hT μ ℱ W hW hWsq hW₂
    u v (fun t ω => V ω t) hVP (fun t => ae_of_all _ (fun ω => hV₀ ω t)) hV hMean
    J K hJm hKm hJM hKM hJ hK t
  obtain ⟨hQ,hFactor⟩ := varianceClock_factor_occupation_L2_of_progressive hT
    (fun t ω => V ω t) hVP hv₂ hV₂ hMoment t
  have hNoise' : lpNorm N 2 μ ≤ 2*Real.sqrt (m*E) := by
    simpa only [N,E,cl,intervalIntegral.integral_of_le t.2.1] using hNoise
  have hGPath (P : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hP : Measurable P) :
      Measurable (fun ω => G.comp (P ω)) :=
    ContinuousMap.measurable_iff_eval.mpr (fun s =>
      G.continuous.measurable.comp ((ContinuousMap.measurable_eval s).comp hP))
  have hD : Measurable D :=
    ((scalarStoppedPath_continuous t).measurable.comp ((hGPath X hXm).sub (hGPath Z hZm))).norm
  refine varianceClock_coupling_L2 hD.aestronglyMeasurable hN hQ hh hu hb hm hNoise' hFactor ?_
  exact ae_of_all _ (fun ω => (le_of_eq (abs_of_nonneg (norm_nonneg _))).trans
    (norm_varianceClock_path_coupling_le hT u v (V ω) (X ω) (Z ω) (J ω) (K ω)
      (hV₀ ω) hDa hCa' hSign G hh hu hb hG hRange hBound (z₀ ω) (hEqX ω) (hEqZ ω) t))

end DufetelleMath.MathematicalFinance
