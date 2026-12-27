/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.TriangularEquationRestart

/-! Positive-time strong realization of the same selected triangular law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

noncomputable section

namespace LSV.OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}

set_option backward.isDefEq.respectTransparency false in
/-- The restarted law admits a strong realization on any prescribed
independent Brownian basis with the original joint law at the restart.
The replacement moment is equal on the occupation measure and calibrates
the realized process. -/
theorem proposition152_positive_time_realization
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω₀))
    (X : Ω₀ → VectorPath d.T) (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (I : Set ℝ) (hI : IsOpen I)
    (a M b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hb : Measurable b) (hσ : Measurable σ) (hv : Measurable v) (hρ : Measurable ρ)
    (R : ℝ) (hR₀ : 0 ≤ R) (hR₁ : R < 1) (hR : ∀ t ∈ Icc 0 d.T, ∀ z, |ρ (t,z)| ≤ R)
    (A B J L : Ω₀ → C(Icc (0 : ℝ) d.T,ℝ))
    (hA : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => A w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => B w t))
    (hAB : Martingale (fun t w => A w t*B w t - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun s z => ρ (s.val,X z s))) t w) ℱ μ)
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => A w t)
      (d.progressiveRealExtension hT.le (fun t w => calibratedLogPriceVolatility a M v (t.val,X w t))) J)
    (hL : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => B w t)
      (d.progressiveRealExtension hT.le (fun t w => σ (t.val,(X w t).2))) L)
    (hEq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + planarPathCoefficientIntegral
        (calibratedLogPriceDrift a M v) d.T hT.le t.val (X w) + J w t ∧
      (X w t).2 = (X w ⟨0,le_rfl,hT.le⟩).2 +
        planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT.le t.val (X w) + L w t)
    (hDrift : ∀ᵐ w ∂μ, IntegrableOn
      (fun s => b (s,(X w (scalarTimeClamp d.T hT.le s)).2)) (Ioc 0 d.T))
    (hPos : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I)
    (hCal : HasConditionalPriceCalibration hT.le μ X M v)
    (hCoef : TriangularLocalVarianceCoefficients d.T I a v)
    (hCorr : TriangularLocalCorrelationModulus d.T I ρ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδT : δ < d.T)
    (hMarg : ∀ᵐ t ∂volume.restrict (Ioc δ d.T),
      (μ.map (fun w => (X w (scalarTimeClamp d.T hT.le t)).1)).AbsolutelyContinuous volume)
    (N : ℝ × ℝ → ℝ) (hN : Measurable N)
    (hMN : ∀ᵐ t ∂volume.restrict (Ioc 0 (d.T-δ)), ∀ᵐ x ∂volume, M (δ+t,x) = N (t,x))
    (hNreg : TriangularLocalLogMomentH1 (d.T-δ) N)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) (d.T-δ)) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath (d.T-δ)) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,(sub_nonneg.mpr hδT.le)⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t-(Z w).2 s) inferInstance) ν)
    (hZinit : IdentDistrib (fun w => X w ⟨δ,hδ,hδT.le⟩)
      (fun w => (Z w).1) μ ν)
    (hZlaw : ∀ (s t : Icc (0 : ℝ) (d.T-δ)) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun w => (Z w).2 t-(Z w).2 s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) ν)
    (hZB : FiniteHorizonBrownian (d.T-δ) (sub_nonneg.mpr hδT.le) ν 𝒢 (fun t w => ((Z w).2 t).1))
    (hZU : FiniteHorizonBrownian (d.T-δ) (sub_nonneg.mpr hδT.le) ν 𝒢 (fun t w => ((Z w).2 t).2)) :
    let e := d.scalarRestart δ ⟨hδ,hδT.le⟩
    let h₀ := sub_nonneg.mpr hδT.le
    let a' := scalarTimeShiftCoefficient a δ
    let b' := scalarTimeShiftCoefficient b δ
    let σ' := scalarTimeShiftCoefficient σ δ
    let v' := fun z : ℝ × (ℝ × ℝ) => v (δ+z.1,z.2)
    let ρ' := fun z : ℝ × (ℝ × ℝ) => ρ (δ+z.1,z.2)
    let c := FactorFirstCoefficients.ofCalibrated a' N b' σ' v' ρ'
      (scalarTimeShiftCoefficient_measurable a ha δ) hN
      (scalarTimeShiftCoefficient_measurable b hb δ) (scalarTimeShiftCoefficient_measurable σ hσ δ)
      (hv.comp ((measurable_const.add measurable_fst).prodMk measurable_snd))
      (hρ.comp ((measurable_const.add measurable_fst).prodMk measurable_snd))
    e.ScalarFactorPathwiseUniqueForIntegrableDriftIn h₀ c I →
    ∃ G : (ℝ × ℝ) × VectorPath e.T → VectorPath e.T, Measurable G ∧
      (∀ t, Measurable[relativeCompletedFiltration ν 𝒢 t] (fun w => G (Z w) t)) ∧
      ((fun w => G (Z w) ⟨0,le_rfl,h₀⟩) =ᵐ[ν] fun w => (Z w).1) ∧
      IdentDistrib (restartPlanarPath hδ ∘ X) (G ∘ Z) μ ν ∧
      e.HasTriangularLogEquations h₀ a' N b' σ' v' ρ' ν (relativeCompletedFiltration ν 𝒢) (G ∘ Z)
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
      HasConditionalPriceCalibration h₀ ν (G ∘ Z) N v' ∧
      HasConditionalPriceCalibration h₀ ν (G ∘ Z) (scalarTimeShiftCoefficient M δ) v' := by
  intro e h₀ a' b' σ' v' ρ' c huniq
  let ℱ' := restartFiltration hδ (relativeCompletedFiltration μ ℱ)
  let X' : Ω₀ → VectorPath e.T := restartPlanarPath hδ ∘ X
  let A' := restartIntegralPath hδ hδT.le ∘ A
  let B' := restartIntegralPath hδ hδT.le ∘ B
  let J' := restartIntegralPath hδ hδT.le ∘ J
  let L' := restartIntegralPath hδ hδT.le ∘ L
  let M' := scalarTimeShiftCoefficient M δ
  have heT : 0 < e.T := sub_pos.mpr hδT
  have hℱ' : relativeCompletedFiltration μ ℱ' = ℱ' :=
    restartFiltration_relativeComplete hδ (relativeCompletedFiltration_idempotent μ ℱ)
  obtain ⟨hX',hA',hB',hAB',hJ',hL',hEq',hDrift'⟩ :=
    triangular_log_equations_restart (hT := hT) ℱ X hX a M b σ v ρ ha hM hσ hv hρ R hR
      A B J L hA hB hAB hJ hL hEq hDrift δ hδ hδT
  have hMarg' : ∀ᵐ t ∂volume.restrict (Ioc 0 e.T),
      (μ.map (fun w => (X' w (scalarTimeClamp e.T h₀ t)).1)).AbsolutelyContinuous volume := by
    have H := (restart_time_measurePreserving d.T δ).quasiMeasurePreserving.ae hMarg
    filter_upwards [H,ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht ht'
    change (μ.map (fun w => (X w (restartTime hδ (scalarTimeClamp (d.T-δ) h₀ t))).1)).AbsolutelyContinuous volume
    rw [scalarTimeClamp_restart hδ hδT.le (Ioc_subset_Icc_self ht')]
    exact ht
  have hCal' := conditional_price_calibration_restart (hT := hT) δ hδ hδT X M v hCal
  have ha' := scalarTimeShiftCoefficient_measurable a ha δ
  have hb' := scalarTimeShiftCoefficient_measurable b hb δ
  have hσ' := scalarTimeShiftCoefficient_measurable σ hσ δ
  have hM' := scalarTimeShiftCoefficient_measurable M hM δ
  have hv' : Measurable v' := hv.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hρ' : Measurable ρ' := hρ.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  obtain ⟨hJN,hEqN,hCalN⟩ := triangular_log_price_change_representative (hT := heT)
    ℱ' hℱ' X' hX' (fun t w => A' w t) J' a' M' N v' ha' hM' hN hv' hMarg' hMN
      hJ' (hEq'.mono (fun _ hw t => (hw t).1)) hCal'
  have hPos' : ∀ᵐ w ∂μ, ∀ t, (X' w t).2 ∈ I :=
    hPos.mono (fun _ hw t => hw (restartTime hδ t))
  have hZinit' : IdentDistrib (fun w => X' w ⟨0,le_rfl,h₀⟩) (fun w => (Z w).1) μ ν := by
    have ht : restartTime hδ ⟨0,le_rfl,h₀⟩ = ⟨δ,hδ,hδT.le⟩ := Subtype.ext (add_zero _)
    simpa only [X',restartPlanarPath,Function.comp_apply,ContinuousMap.coe_mk,ht] using hZinit
  have hR' : ∀ t ∈ Icc 0 e.T, ∀ z, |ρ' (t,z)| ≤ R := by
    intro t ht z
    have hu : t ≤ d.T-δ := ht.2
    exact hR (δ+t) ⟨add_nonneg hδ ht.1,by linarith⟩ z
  have hBoth : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) e.T,
      (X' w t).1 = (X' w ⟨0,le_rfl,h₀⟩).1 + planarPathCoefficientIntegral
        (calibratedLogPriceDrift a' N v') e.T h₀ t.val (X' w) + J' w t ∧
      (X' w t).2 = (X' w ⟨0,le_rfl,h₀⟩).2 +
        planarPathCoefficientIntegral (fun z => b' (z.1,z.2.2)) e.T h₀ t.val (X' w) + L' w t := by
    filter_upwards [hEqN,hEq'] with w hx hy t
    exact ⟨hx t,(hy t).2⟩
  obtain ⟨W,_,hWB,hWU,_,G,hG,hπ,hi,hpast,_,hReal⟩ :=
    proposition152_strong_realization (hT := heT) I hI a' ha' N b' σ' v' ρ'
      hN hb' hσ' hv' hρ' R hR₀ hR₁ hR' μ ℱ' X' hX' hPos'
      A' B' hA' hB' hAB' J' L' hJN hL' hBoth hDrift'
      ν 𝒢 Z hZ hZ₀ hZw hZind hZinit' hZlaw hZB hZU huniq hNreg
      (TriangularLocalVarianceCoefficients.restart hCoef hδ)
      (TriangularLocalCorrelationModulus.restart hCorr hδ)
  let Y := G ∘ Z
  let 𝒢c := relativeCompletedFiltration ν 𝒢
  let Q := μ.map (fun w => (X' w,W w))
  have hXm : Measurable X' :=
    ContinuousMap.measurable_iff_eval.2 (fun t => (hX' t).mono (ℱ'.le t) le_rfl)
  have hπ' : HasLaw (fun w => (Y w,(Z w).2)) Q ν := hπ
  have hYm : Measurable Y := hG.comp hZ
  have hLaw : IdentDistrib X' Y μ ν := by
    refine ⟨hXm.aemeasurable,hYm.aemeasurable,?_⟩
    have hh := congrArg (Measure.map Prod.fst) hπ'.map_eq
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hπ'.aemeasurable] at hh
    let ℱc := relativeCompletedFiltration μ ℱ'
    have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 (fun t =>
      (((hWB.stronglyAdapted t).mono (ℱc.le t)).prodMk
        ((hWU.stronglyAdapted t).mono (ℱc.le t))).measurable)
    have hQ : Q.map Prod.fst = μ.map X' :=
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hXm.prodMk hWm).aemeasurable
    exact hQ.symm.trans hh.symm
  have hAdapt (t : Icc (0 : ℝ) e.T) : Measurable[𝒢c t] (fun w => Y w t) :=
    ((jointFactor_state_eval_measurable t).mono
      (le_relativeCompletedFiltration Q (jointFactorPathFiltration e.T) t) le_rfl).comp (hpast t)
  have hInitial : (fun w => Y w ⟨0,le_rfl,h₀⟩) =ᵐ[ν] fun w => (Z w).1 :=
    hi.mono (fun w hw => congrArg Prod.fst hw)
  exact ⟨G,hG,hAdapt,hInitial,hLaw,hReal,
    HasConditionalPriceCalibration.congr_path_law h₀ hXm hYm hLaw hN hv' hCalN,
    HasConditionalPriceCalibration.congr_path_law h₀ hXm hYm hLaw hM' hv' hCal'⟩


/-- The selected conditional variance given by the weak law's factor
kernel, with the original time and price arguments. -/
def restartKernelMoment (u : Kernel (ℝ × ℝ) ℝ) (v : ℝ × (ℝ × ℝ) → ℝ) : ℝ × ℝ → ℝ :=
  fun tx => ∫ y, v (tx.1,(tx.2,y)) ∂u tx

theorem restartKernelMoment_measurable (u : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel u]
    (v : ℝ × (ℝ × ℝ) → ℝ) (hv : Measurable v) : Measurable (restartKernelMoment u v) :=
  (hv.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable
    |>.integral_kernel_prod_right' (κ := u) |>.measurable

set_option backward.isDefEq.respectTransparency false in
/-- The centered entropy budget (15.8) gives a positive-time strong
realization of the selected weak law. The extra integral has precisely
the price-dependent form in the book and vanishes when the score is zero. -/
theorem proposition152_positive_time_realization_from_centering
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω₀))
    (X : Ω₀ → VectorPath d.T) (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (I : Set ℝ) (hI : IsOpen I)
    (a b σ : ℝ × ℝ → ℝ) (v ρ : ℝ × (ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hσ : Measurable σ) (hv : Measurable v) (hρ : Measurable ρ)
    (q : ℝ × ℝ → ℝ) (u : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel u]
    (vMin vMax aMin : ℝ) (hvMin : 0 < vMin) (hvMax : vMin ≤ vMax) (haMin : 0 < aMin)
    (f ell : (ℝ × ℝ) × ℝ → ℝ) (hf : Measurable f) (hell : Measurable ell)
    (R : ℝ) (hR₀ : 0 ≤ R) (hR₁ : R < 1) (hR : ∀ t ∈ Icc 0 d.T, ∀ z, |ρ (t,z)| ≤ R)
    (A B J L : Ω₀ → C(Icc (0 : ℝ) d.T,ℝ))
    (hA : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => A w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => B w t))
    (hAB : Martingale (fun t w => A w t*B w t - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun s z => ρ (s.val,X z s))) t w) ℱ μ)
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => A w t)
      (d.progressiveRealExtension hT.le (fun t w => calibratedLogPriceVolatility a (restartKernelMoment u v) v (t.val,X w t))) J)
    (hL : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => B w t)
      (d.progressiveRealExtension hT.le (fun t w => σ (t.val,(X w t).2))) L)
    (hEq : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + planarPathCoefficientIntegral
        (calibratedLogPriceDrift a (restartKernelMoment u v) v) d.T hT.le t.val (X w) + J w t ∧
      (X w t).2 = (X w ⟨0,le_rfl,hT.le⟩).2 +
        planarPathCoefficientIntegral (fun z => b (z.1,z.2.2)) d.T hT.le t.val (X w) + L w t)
    (hDrift : ∀ᵐ w ∂μ, IntegrableOn
      (fun s => b (s,(X w (scalarTimeClamp d.T hT.le s)).2)) (Ioc 0 d.T))
    (hPos : ∀ᵐ w ∂μ, ∀ t, (X w t).2 ∈ I)
    (hCal : HasConditionalPriceCalibration hT.le μ X (restartKernelMoment u v) v)
    (hCoef : TriangularLocalVarianceCoefficients d.T I a v)
    (hCorr : TriangularLocalCorrelationModulus d.T I ρ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδT : δ < d.T)
    (hMarg : ∀ᵐ t ∂volume.restrict (Ioc δ d.T),
      (μ.map (fun w => (X w (scalarTimeClamp d.T hT.le t)).1)).AbsolutelyContinuous volume)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) (d.T-δ)) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (ℝ × ℝ) × VectorPath (d.T-δ)) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,(sub_nonneg.mpr hδT.le)⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZind : ∀ s t, s ≤ t → Indep (𝒢 s)
      (MeasurableSpace.comap (fun w => (Z w).2 t-(Z w).2 s) inferInstance) ν)
    (hZinit : IdentDistrib (fun w => X w ⟨δ,hδ,hδT.le⟩)
      (fun w => (Z w).1) μ ν)
    (hZlaw : ∀ (s t : Icc (0 : ℝ) (d.T-δ)) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      HasLaw (fun w => (Z w).2 t-(Z w).2 s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) ν)
    (hZB : FiniteHorizonBrownian (d.T-δ) (sub_nonneg.mpr hδT.le) ν 𝒢 (fun t w => ((Z w).2 t).1))
    (hZU : FiniteHorizonBrownian (d.T-δ) (sub_nonneg.mpr hδT.le) ν 𝒢 (fun t w => ((Z w).2 t).2)) :
    let e := d.scalarRestart δ ⟨hδ,hδT.le⟩
    let h₀ := sub_nonneg.mpr hδT.le
    let a' := scalarTimeShiftCoefficient a δ
    let b' := scalarTimeShiftCoefficient b δ
    let σ' := scalarTimeShiftCoefficient σ δ
    let v' := fun z : ℝ × (ℝ × ℝ) => v (δ+z.1,z.2)
    let ρ' := fun z : ℝ × (ℝ × ℝ) => ρ (δ+z.1,z.2)
    let M := restartKernelMoment u v
    let V := fun z : (ℝ × ℝ) × ℝ => v (z.1.1,(z.1.2,z.2))
    let w := fun z : (ℝ × ℝ) × ℝ => V z/M z.1
    let m := fun tx => ∫ y, w (tx,y)*f (tx,y) ∂u tx
    let n := fun tx => ∫ y, w (tx,y)*ell (tx,y) ∂u tx
    let D := fun tx => ∫ y, w (tx,y)*(f (tx,y)-m tx)^2 ∂u tx
    let P := fun tx => ∫ y, (ell (tx,y))^2 ∂u tx
    let τ := volume.restrict (Ioc δ d.T)
    let c := FactorFirstCoefficients.ofCalibrated a' (scalarTimeShiftCoefficient M δ) b' σ' v' ρ'
      (scalarTimeShiftCoefficient_measurable a ha δ)
      (scalarTimeShiftCoefficient_measurable M (restartKernelMoment_measurable u v hv) δ)
      (scalarTimeShiftCoefficient_measurable b hb δ) (scalarTimeShiftCoefficient_measurable σ hσ δ)
      (hv.comp ((measurable_const.add measurable_fst).prodMk measurable_snd))
      (hρ.comp ((measurable_const.add measurable_fst).prodMk measurable_snd))
    (∀ᵐ tx ∂τ.prod volume,
      (∀ᵐ y ∂u tx, V (tx,y) ∈ Icc vMin vMax) ∧
      Integrable (fun y => f (tx,y)) (u tx) ∧ (∫ y, f (tx,y) ∂u tx) = 0 ∧
      MemLp (fun y => ell (tx,y)) 2 (u tx) ∧
      Integrable (fun y => w (tx,y)*(f (tx,y)-m tx)^2) (u tx)) →
    (∀ᵐ t ∂τ, HasWeakScalarDerivative (fun x => M (t,x)) (fun x => M (t,x)*(m (t,x)+n (t,x)))) →
    (∀ R : ℝ, 0 < R → ∃ qMin : ℝ, 0 < qMin ∧
      let κ := τ.prod (volume.restrict (Icc (-R) R))
      (∀ᵐ tx ∂κ, aMin ≤ a tx ∧ qMin ≤ q tx) ∧
      Integrable (fun tx => a tx*q tx*D tx) κ ∧ Integrable (fun tx => q tx*P tx) κ) →
    e.ScalarFactorPathwiseUniqueForIntegrableDriftIn h₀ c I →
    ∃ N : ℝ × ℝ → ℝ, Measurable N ∧ TriangularLocalLogMomentH1 e.T N ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 e.T), ∀ᵐ x ∂volume, M (δ+t,x) = N (t,x)) ∧
      ∃ G : (ℝ × ℝ) × VectorPath e.T → VectorPath e.T, Measurable G ∧
      (∀ t, Measurable[relativeCompletedFiltration ν 𝒢 t] (fun w => G (Z w) t)) ∧
      ((fun w => G (Z w) ⟨0,le_rfl,h₀⟩) =ᵐ[ν] fun w => (Z w).1) ∧
      IdentDistrib (restartPlanarPath hδ ∘ X) (G ∘ Z) μ ν ∧
      e.HasTriangularLogEquations h₀ a' N b' σ' v' ρ' ν (relativeCompletedFiltration ν 𝒢) (G ∘ Z)
        (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
      HasConditionalPriceCalibration h₀ ν (G ∘ Z) N v' ∧
      HasConditionalPriceCalibration h₀ ν (G ∘ Z) (scalarTimeShiftCoefficient M δ) v' := by
  intro e h₀ a' b' σ' v' ρ' M V w m n D P τ c hgood hweak hbudgets huniq
  have hV : Measurable V := hv.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hM := restartKernelMoment_measurable u v hv
  obtain ⟨N,hNm,_,he,hNreg⟩ :=
    triangular_logMoment_restart_from_centering hvMin hvMax haMin u a q V f ell hV hf hell hgood hweak hbudgets
  have he' : ∀ᵐ t ∂volume.restrict (Ioc 0 e.T), ∀ᵐ x ∂volume, M (δ+t,x) = N (t,x) :=
    he.mono (fun _ ht => ht.symm)
  refine ⟨N,hNm,hNreg,he',?_⟩
  exact proposition152_positive_time_realization (hT := hT)
    ℱ X hX I hI a M b σ v ρ ha hM hb hσ hv hρ R hR₀ hR₁ hR
    A B J L hA hB hAB hJ hL hEq hDrift hPos hCal hCoef hCorr
    δ hδ hδT hMarg N hNm he' hNreg ν 𝒢 Z hZ hZ₀ hZw hZind hZinit hZlaw hZB hZU huniq

end LSV.OriginalLSVCoefficientValues
