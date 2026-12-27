/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerL2Representation
import Foundations.Probability.MartingaleIncrementSecondMoment
import DufetelleMath.MathematicalFinance.RealizedSquaredReturnCalendar
import LSV.LocalizedItoCompletion
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Energy of a deterministic interval increment of the finite-energy stochastic integral. -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal InnerProductSpace

namespace DufetelleMath.MathematicalFinance

open LSV DufetelleMath.Analysis DufetelleMath.Probability

/-- The finite-energy stochastic integral satisfies its isometry on any
subinterval, with exactly the quadratic variation accumulated there. -/
theorem finiteEnergyItoIntegral_increment_isometry
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J) (hJM : Martingale J ℱ μ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2 - t.1) ℱ μ)
    (hW2 : ∀ t, MemLp (W t) 2 μ) {s t : Icc (0 : ℝ) d.T} (hst : s ≤ t) :
    (∫ ω, J t ω - J s ω ∂μ) = 0 ∧
      (∫ ω, (J t ω - J s ω)^2 ∂μ) = ∫ ω, (∫ u in Ioc s.1 t.1, (F u ω)^2) ∂μ := by
  have hInc := martingale_increment_mean_and_square hJM hst (hJ.integral_memLp s) (hJ.integral_memLp t)
  refine ⟨hInc.1,?_⟩
  rw [hInc.2,hJ.isometry (hT := hT) hW hQ hW2 t,hJ.isometry (hT := hT) hW hQ hW2 s]
  let G := fun z : Ω × ℝ => (F z.2 z.1)^2
  have hG : Integrable G (μ.prod (volume.restrict (Ioc 0 d.T))) := hJ.integrand_memLp.integrable_sq
  have hS : Ioc 0 s.1 ⊆ Ioc 0 d.T := Ioc_subset_Ioc_right s.2.2
  have hT' : Ioc 0 t.1 ⊆ Ioc 0 d.T := Ioc_subset_Ioc_right t.2.2
  have hST : Ioc s.1 t.1 ⊆ Ioc 0 d.T := Ioc_subset_Ioc s.2.1 t.2.2
  have hIs : Integrable (fun ω => ∫ u in Ioc 0 s.1, (F u ω)^2) μ :=
    (hG.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hS le_rfl))).integral_prod_left
  have hIt : Integrable (fun ω => ∫ u in Ioc 0 t.1, (F u ω)^2) μ :=
    (hG.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono hT' le_rfl))).integral_prod_left
  rw [← integral_sub hIt hIs]
  apply integral_congr_ae
  have hf := hG.prod_right_ae
  filter_upwards [hf] with ω hω
  have hws : IntegrableOn (fun u => (F u ω)^2) (Ioc 0 s.1) := hω.mono_measure (Measure.restrict_mono hS le_rfl)
  have hwst : IntegrableOn (fun u => (F u ω)^2) (Ioc s.1 t.1) := hω.mono_measure (Measure.restrict_mono hST le_rfl)
  have hunion : Ioc 0 s.1 ∪ Ioc s.1 t.1 = Ioc 0 t.1 := Ioc_union_Ioc_eq_Ioc s.2.1 hst
  have hdisjoint : Disjoint (Ioc 0 s.1) (Ioc s.1 t.1) := Set.disjoint_left.mpr (fun _ h₁ h₂ => h₁.2.not_gt h₂.1)
  change (∫ u in Ioc 0 t.1, (F u ω)^2) - (∫ u in Ioc 0 s.1, (F u ω)^2) = _
  rw [← hunion, setIntegral_union hdisjoint measurableSet_Ioc hws hwst]
  ring

/-- A certified daily interval prices an actual log increment with the
finite-energy Itô part and its accompanying variance drift. The input
field represents the instantaneous quadratic variance in L². -/
theorem SquaredReturnDailyBudget.interval_of_finiteEnergy_logIncrement
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0 : ℝ) d.T → Ω → ℝ} {F : ℝ → Ω → ℝ} {J : Icc (0 : ℝ) d.T → Ω → ℝ}
    (b : SquaredReturnDailyBudget) (hb : b.verify = true)
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J) (hJM : Martingale J ℱ μ)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2 - t.1) ℱ μ)
    (hW2 : ∀ t, MemLp (W t) 2 μ) {s t : Icc (0 : ℝ) d.T} (hst : s ≤ t)
    (R : Ω → ℝ)
    (hDyn : ∀ᵐ x ∂μ, R x = J t x - J s x - (∫ u in Ioc s.1 t.1, (F u x)^2)/2)
    (c : ℝ → Lp ℝ 2 μ) (hc : IntegrableOn c (Ioc s.1 t.1))
    (hRep : ∀ᵐ u ∂volume.restrict (Ioc s.1 t.1), (c u : Ω → ℝ) =ᵐ[μ] fun x => (F u x)^2)
    (hMean : (∫ u in Ioc s.1 t.1, (∫ x, c u x ∂μ)) = (b.meanVariance : ℝ))
    (hDev : (∫ u in Ioc s.1 t.1, Real.sqrt (Var[fun x => c u x; μ])) ≤
      (b.meanVariance : ℝ) * Real.sqrt (b.dispersionSq : ℝ)) :
    (b.midpoint : ℝ) - (b.radiusUpper : ℝ) ≤ (∫ x, R x ^ 2 ∂μ) ∧
      (∫ x, R x ^ 2 ∂μ) ≤ (b.midpoint : ℝ) + (b.radiusUpper : ℝ) := by
  let ν := volume.restrict (Ioc s.1 t.1)
  have hInc := finiteEnergyItoIntegral_increment_isometry (hT := hT) hJ hJM hW hQ hW2 hst
  have hInt := ((hJ.integral_memLp t).sub (hJ.integral_memLp s))
  let N : Lp ℝ 2 μ := hInt.toLp (J t - J s)
  have hNae : (N : Ω → ℝ) =ᵐ[μ] fun x => J t x - J s x := hInt.coeFn_toLp
  have hN : (∫ x, N x ∂μ) = 0 := (integral_congr_ae hNae).trans hInc.1
  have hF : Integrable (fun z : ℝ × Ω => (F z.1 z.2)^2) (ν.prod μ) := by
    let G := fun z : Ω × ℝ => (F z.2 z.1)^2
    have hG : Integrable G (μ.prod (volume.restrict (Ioc 0 d.T))) := hJ.integrand_memLp.integrable_sq
    exact (hG.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Ioc_subset_Ioc s.2.1 t.2.2) le_rfl))).swap
  have hCae : (fun x => (∫ u, c u ∂ν) x) =ᵐ[μ] fun x => ∫ u in Ioc s.1 t.1, (F u x)^2 :=
    integral_L2_ae_eq_pathwise c hc _ hF hRep
  have hU : ‖N‖^2 = (b.meanVariance : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hEq : (∫ x, ⟪N x, N x⟫_ℝ ∂μ) = ∫ x, (J t x - J s x)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hNae] with x hx
      rw [hx,Real.inner_apply,pow_two]
    rw [hEq,hInc.2]
    exact (integral_congr_ae hCae.symm).trans ((integral_mean_accumulatedVariance c hc).trans hMean)
  have hPrice : (∫ x, R x ^ 2 ∂μ) = ∫ x, (N x - (∫ u, c u ∂ν) x / 2)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hDyn,hNae,hCae] with x hx hn hf
    rw [hx,hn,hf]
  rw [hPrice]
  exact b.interval_of_variance_process hb N c hc hN hU hMean hDev

end DufetelleMath.MathematicalFinance
