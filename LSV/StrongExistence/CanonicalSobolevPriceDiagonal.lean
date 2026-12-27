/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CanonicalSobolevPriceBracket
import LSV.StrongExistence.PricePathDiagonal
import LSV.StrongExistence.AdaptedPlanarExit

/-! Restricted uniqueness for the real-factor canonical price equations. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {S : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- The localized coefficient, marginal and Sobolev hypotheses used for
the price of the specified canonical law with real factor. -/
structure RealFactorPriceComparison (S : d.WholeSpaceDensityCurve hT lam hlam μ₀)
    (q : ℝ × ℝ → ℝ≥0∞) (p : ℝ) : Prop where
  coefficients : ∀ R : ℝ, 0 < R →
      ∃ V La Lv Lr : ℝ, 0 ≤ V ∧ 0 ≤ La ∧ 0 ≤ Lv ∧ 0 ≤ Lr ∧
        ∀ t ∈ Icc 0 d.T, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ Icc (-R) R,
          |Real.sqrt (Real.exp (d.ell (t,(x,z))))| ≤ V ∧
          |d.a (t,x) - d.a (t,y)| ≤ La * |x - y| ∧
          |Real.sqrt (Real.exp (d.ell (t,(x,z)))) - Real.sqrt (Real.exp (d.ell (t,(y,z))))| ≤ Lv * |x - y| ∧
          |d.rho (t,(x,z)) - d.rho (t,(y,z))| ≤ Lr * |x - y|
  sobolev : ∀ (R s t : ℝ), 0 < R → 0 < s → s ≤ t → t ≤ d.T →
      let J := Icc (-R - 1) (R + 1)
      let ν := volume.restrict (Ioc s t)
      ∃ (c : ℝ≥0∞) (F D : ℝ × ℝ → ℝ), c ≠ ∞ ∧ Measurable F ∧ Measurable D ∧
        (∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc (-R) R), q (t,x) ≤ c) ∧
        (∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict J,
          F (t,x) = (Real.sqrt (d.wholeSpaceConditionalMoment S.density (t,x)))⁻¹) ∧
        (∀ᵐ t ∂ν, ∀ x ∈ J, ∀ y ∈ J, IntervalIntegrable (fun z => D (t,z)) volume x y ∧
          F (t,y) - F (t,x) = ∫ z in x..y, D (t,z)) ∧
        (∫⁻ t, ((1 + ∫⁻ y in J,
          ENNReal.ofReal |F (t,y)| ^ p + ENNReal.ofReal |D (t,y)| ^ p) ^ (1 / p))^2 ∂ν) ≠ ∞

/-- The two separate norms and the absolutely continuous representatives
provided by Lemma 15.3 give the Sobolev input to the real-factor comparison. -/
theorem RealFactorPriceComparison.of_mixed_estimates (q : ℝ × ℝ → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (hCoef : ∀ R : ℝ, 0 < R →
      ∃ V La Lv Lr : ℝ, 0 ≤ V ∧ 0 ≤ La ∧ 0 ≤ Lv ∧ 0 ≤ Lr ∧
        ∀ t ∈ Icc 0 d.T, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ z ∈ Icc (-R) R,
          |Real.sqrt (Real.exp (d.ell (t,(x,z))))| ≤ V ∧
          |d.a (t,x) - d.a (t,y)| ≤ La * |x - y| ∧
          |Real.sqrt (Real.exp (d.ell (t,(x,z)))) - Real.sqrt (Real.exp (d.ell (t,(y,z))))| ≤ Lv * |x - y| ∧
          |d.rho (t,(x,z)) - d.rho (t,(y,z))| ≤ Lr * |x - y|)
    (hEst : ∀ (R s t : ℝ), 0 < R → 0 < s → s ≤ t → t ≤ d.T →
      let J := Icc (-R - 1) (R + 1)
      let J' := Ioc (-R - 1) (R + 1)
      let ν := volume.restrict (Ioc s t)
      ∃ (c C : ℝ≥0∞) (F D : ℝ × ℝ → ℝ), c ≠ ∞ ∧ C ≠ ∞ ∧ Measurable F ∧ Measurable D ∧
        (∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (Icc (-R) R), q (t,x) ≤ c) ∧
        (∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict J,
          F (t,x) = (Real.sqrt (d.wholeSpaceConditionalMoment S.density (t,x)))⁻¹) ∧
        (∀ᵐ t ∂ν, AbsolutelyContinuousOnInterval (fun x => F (t,x)) (-R - 1) (R + 1) ∧
          (fun x => D (t,x)) =ᵐ[volume.restrict J'] deriv (fun x => F (t,x))) ∧
        (∀ᵐ t ∂ν, (∫⁻ x in J', ENNReal.ofReal |F (t,x)| ^ p) ≤ C) ∧
        (∫⁻ t, (∫⁻ x in J', ENNReal.ofReal |D (t,x)| ^ p) ^ (2 / p) ∂ν) ≠ ∞) :
    S.RealFactorPriceComparison q p := by
  refine ⟨hCoef, fun R s t hR hs hst ht => ?_⟩
  obtain ⟨c, C, F, D, hc, hC, hF, hD, hBound, hRep, hAC, hA, hB⟩ := hEst R s t hR hs hst ht
  have hJ : -R - 1 ≤ R + 1 := by linarith
  obtain ⟨hFTC, hE⟩ :=
    sobolev_primitive_mixed_energy (volume.restrict (Ioc s t)) hJ hp F D hF hD hAC C hC hA hB
  exact ⟨c, F, D, hc, hF, hD, hBound, hRep, hFTC, hE⟩

/-- Two real-factor canonical solutions with the prescribed price marginal,
the same initial point, and the same factor and Brownian inputs are
indistinguishable. The bracket budget is derived on the common successive
exit times from the local hypotheses of Proposition 15.4. -/
theorem HasExponentialFactorFirstEquations.ae_eq_of_real_factor_sobolev
    [Fact (0 ≤ d.T)] {Ω : Type*} [MeasurableSpace Ω]
    (H : WholeSpaceGeneratorFluxes S) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t ω => X ω t)) (hYa : StronglyAdapted ℱ (fun t ω => Y ω t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ ω, Continuous (B · ω)) (hUc : ∀ ω, Continuous (U · ω))
    (hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ)
    (hX : S.HasExponentialFactorFirstEquations μ ℱ X B U)
    (hY : S.HasExponentialFactorFirstEquations μ ℱ Y B U)
    (hinit : ∀ᵐ ω ∂μ, X ω ⟨0, le_rfl, hT.le⟩ = Y ω ⟨0, le_rfl, hT.le⟩)
    (hfactor : ∀ᵐ ω ∂μ, ∀ t, (X ω t).2 = (Y ω t).2)
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q)
    (hMargX : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      μ.map (fun ω => (X ω (scalarTimeClamp d.T hT.le t)).1) = volume.withDensity (fun x => q (t,x)))
    (hMargY : ∀ᵐ t ∂volume.restrict (Ioc 0 d.T),
      μ.map (fun ω => (Y ω (scalarTimeClamp d.T hT.le t)).1) = volume.withDensity (fun x => q (t,x)))
    {p : ℝ} (hp : 1 < p)
    (hComparison : S.RealFactorPriceComparison q p) :
    X =ᵐ[μ] Y := by
  let χX := fun (n : ℕ) ω => planarPathExit d.T hT.le (n + 1 : ℝ) (X ω)
  let χY := fun (n : ℕ) ω => planarPathExit d.T hT.le (n + 1 : ℝ) (Y ω)
  let χ := fun n ω => min (χX n ω) (χY n ω)
  have hχ (n : ℕ) : IsStoppingTime ℱ (fun ω => (χ n ω : WithTop (Icc (0 : ℝ) d.T))) := by
    simpa only [χ, χX, χY, WithTop.coe_min] using
      (planarPathExit_adapted ℱ X hXa (n + 1)).min (planarPathExit_adapted ℱ Y hYa (n + 1))
  have hχm : ∀ᵐ ω ∂μ, Monotone (χ · ω) := ae_of_all _ (fun ω m n hmn => by
    have hm : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    exact min_le_min
      (energyLevelStop_mono_level (fun t (Z : VectorPath d.T) => ‖planarStoppedPath t Z‖) (X ω) hm)
      (energyLevelStop_mono_level (fun t (Z : VectorPath d.T) => ‖planarStoppedPath t Z‖) (Y ω) hm))
  have hχe : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (χ n ω).val = d.T := by
    refine ae_of_all _ (fun ω => ?_)
    obtain ⟨N, hN⟩ := energyLevelStop_exhausts
      (fun t (Z : VectorPath d.T) => ‖planarStoppedPath t Z‖) planarStoppedPath_norm_monotone (X ω)
    obtain ⟨M, hM⟩ := energyLevelStop_exhausts
      (fun t (Z : VectorPath d.T) => ‖planarStoppedPath t Z‖) planarStoppedPath_norm_monotone (Y ω)
    refine ⟨max N M, fun n hn => ?_⟩
    change min (χX n ω).val (χY n ω).val = d.T
    have hx := congrArg Subtype.val (hN n ((le_max_left N M).trans hn))
    have hy := congrArg Subtype.val (hM n ((le_max_right N M).trans hn))
    change (χX n ω).val = d.T at hx
    change (χY n ω).val = d.T at hy
    rw [hx, hy, min_self]
  refine hX.ae_eq_of_price_bracket_budget H μ ℱ hc X Y hXa hYa B U hB hU hBc hUc hBU hY hinit hfactor
    χ hχ hχm hχe (fun _ _ => min_le_left _ _) (fun _ _ => min_le_right _ _) ?_
  dsimp only
  intro n s t hs hst
  let ν := volume.restrict (Ioc s.val t.val)
  let R := (n + 1 : ℝ)
  have hR : 0 < R := by dsimp [R]; positivity
  let X₀ := fun r ω => X ω (scalarTimeClamp d.T hT.le r)
  let Y₀ := fun r ω => Y ω (scalarTimeClamp d.T hT.le r)
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2
    (fun u => ((hXa u).mono (ℱ.le u)).measurable)
  have hYm : Measurable Y := ContinuousMap.measurable_iff_eval.2
    (fun u => ((hYa u).mono (ℱ.le u)).measurable)
  have hX₀ : Measurable (fun w : ℝ × Ω => X₀ w.1 w.2) := by
    have h : Continuous (fun w : VectorPath d.T × Icc (0 : ℝ) d.T => w.1 w.2) := by fun_prop
    exact h.measurable.comp ((hXm.comp measurable_snd).prodMk
      ((scalarTimeClamp d.T hT.le).continuous.measurable.comp measurable_fst))
  have hY₀ : Measurable (fun w : ℝ × Ω => Y₀ w.1 w.2) := by
    have h : Continuous (fun w : VectorPath d.T × Icc (0 : ℝ) d.T => w.1 w.2) := by fun_prop
    exact h.measurable.comp ((hYm.comp measurable_snd).prodMk
      ((scalarTimeClamp d.T hT.le).continuous.measurable.comp measurable_fst))
  have hsub : Ioc s.val t.val ⊆ Ioc (0 : ℝ) d.T :=
    fun _ hw => ⟨hs.trans hw.1, hw.2.trans t.property.2⟩
  have hst' : s.val ≤ t.val := hst
  obtain ⟨c, F, D, hc', hF, hD, hBound, hRep, hFTC, hE⟩ :=
    hComparison.sobolev R s.val t.val hR hs hst' t.property.2
  obtain ⟨V, La, Lv, Lr, hV, hLa, hLv, hLr, hCoef⟩ := hComparison.coefficients R hR
  have hTime : ∀ᵐ r ∂ν, r ∈ Icc 0 d.T :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun r hr => Ioc_subset_Icc_self (hsub hr))
  let active := fun w : ℝ × Ω => w.1 ≤ (χ n w.2).val
  have hf : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, ∀ t, (X w.2 t).2 = (Y w.2 t).2 :=
    Measure.quasiMeasurePreserving_snd.ae hfactor
  have hr : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, w.1 ∈ Ioc s.val t.val :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hactive : ∀ᵐ w : ℝ × Ω ∂ν.prod μ, active w →
      (X₀ w.1 w.2).1 ∈ Icc (-R) R ∧ (Y₀ w.1 w.2).1 ∈ Icc (-R) R ∧
      (X₀ w.1 w.2).2 ∈ Icc (-R) R ∧ (X₀ w.1 w.2).2 = (Y₀ w.1 w.2).2 := by
    filter_upwards [hf, hr] with w he hw ha
    have ht := Ioc_subset_Icc_self (hsub hw)
    have hpos := hs.trans hw.1
    have hx := norm_le_of_positive_time_before_planar_exit hT.le ht hpos (X w.2) (ha.trans (min_le_left _ _))
    have hy := norm_le_of_positive_time_before_planar_exit hT.le ht hpos (Y w.2) (ha.trans (min_le_right _ _))
    exact ⟨abs_le.mp ((norm_fst_le _).trans hx), abs_le.mp ((norm_fst_le _).trans hy),
      abs_le.mp ((norm_snd_le _).trans hx), he _⟩
  obtain ⟨G, hGi, hGe⟩ := exists_integrable_original_price_bracket_budget μ H ν hTime X₀ Y₀ hX₀.fst hY₀.fst
    hR.le hp hV hLa hLv hLr (Icc (-R) R) hCoef q hq c hc'
    (ae_restrict_of_ae_restrict_of_subset hsub hMargX) (ae_restrict_of_ae_restrict_of_subset hsub hMargY)
    hBound active hactive F D hF hD hRep hFTC hE
  have hswap : MeasurePreserving (Prod.swap : Ω × ℝ → ℝ × Ω) (μ.prod ν) (ν.prod μ) :=
    Measure.measurePreserving_swap
  refine ⟨G ∘ Prod.swap, hswap.integrable_comp_of_integrable hGi, ?_⟩
  have hG' := hswap.quasiMeasurePreserving.ae hGe
  have ht' : ∀ᵐ w : Ω × ℝ ∂μ.prod ν, w.2 ∈ Icc 0 d.T :=
    Measure.quasiMeasurePreserving_snd.ae hTime
  filter_upwards [hG', ht'] with w ⟨hG₀, hG⟩ hwt
  refine ⟨hG₀, fun ha => ?_⟩
  have h := hG ha
  have he := scalarTimeClamp_value d.T hT.le w.2 hwt
  dsimp only [Function.comp_apply, X₀, Y₀, Prod.swap] at h ⊢
  rw [he]
  exact h

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
