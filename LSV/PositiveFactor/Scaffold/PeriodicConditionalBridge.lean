/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PeriodicMomentBridge

/-! transfer the two primitive variance power budgets to the actual
rectangular density. The caller must prove both primitive budgets, using
both exponents gamma and omega. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues

private theorem centered_slice_weight_transfer {g : ClassicalPeriodicScalarCurve}
    (S : ClassicalSelectedFiniteDensitySequence g) (L : S.StrongDensityLimit)
    (t : ℝ) (U : ℝ × ℝ → ℝ) :
    let ν := rectangleMeasure g.initial.Lx g.initial.Ly
    let c : ℝ × ℝ := (g.initial.Lx/2,g.initial.Ly/2)
    (Integrable (fun z => U z*S.centeredDensity L (t,z)) volume ↔
      Integrable (fun z => U (z-c)*L.density (t,z)) ν) ∧
    (∫ z, U z*S.centeredDensity L (t,z) ∂volume) =
      ∫ z, U (z-c)*L.density (t,z) ∂ν := by
  intro ν c
  let R := Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly
  let F := fun z : ℝ×ℝ => U z*S.centeredDensity L (t,z)
  let W := fun z : ℝ×ℝ => U (z-c)*L.density (t,z)
  have he : (fun z => F (z+ -c)) = R.indicator W := by
    funext z
    have hc : z+ -c=(z.1-g.initial.Lx/2,z.2-g.initial.Ly/2) := by
      ext <;> simp [c,sub_eq_add_neg]
    dsimp only [F]
    rw [hc, S.centeredDensity_translate L t z]
    by_cases hz : z ∈ R
    · rw [indicator_of_mem hz,indicator_of_mem hz]
      rfl
    · rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero]
  let m := (volume : Measure (ℝ×ℝ))
  have hm : MeasurePreserving (fun z : ℝ×ℝ => z+ -c) m m :=
    measurePreserving_add_right volume (-c)
  have hmb : MeasurableEmbedding (fun z : ℝ×ℝ => z+ -c) :=
    (Homeomorph.addRight (-c)).isClosedEmbedding.measurableEmbedding
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hν : m.restrict R = ν := (Measure.prod_restrict _ _).symm
  constructor
  · have hh := hm.integrable_comp_emb hmb (g := F)
    change Integrable (fun z => F (z+ -c)) m ↔ Integrable F m at hh
    rw [he, integrable_indicator_iff hR,IntegrableOn,hν] at hh
    exact hh.symm
  · have hh := hm.integral_comp hmb F
    change (∫ z, F (z+ -c) ∂m) = ∫ z, F z ∂m at hh
    rw [he,integral_indicator hR,hν] at hh
    exact hh.symm

/-- Actual conditional budgets on a single selected periodic rectangle. -/
theorem positive_periodic_conditional_budgets
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (initial : ProbabilityMeasure (ℝ × ℝ)) (k : ℕ)
    (β a b U N : ℝ) (hβ : 1 ≤ β) (hab : a.HolderConjugate b)
    (hU : 0 ≤ U) (hN : 0 ≤ N)
    (hp : ∀ᵐ t ∂compactTimeMeasure d.T,
      let p := d.periodicEntropyFamilyDensity hT 1 (by norm_num) initial k
      Integrable (fun z => (originalVarianceApproximation d.T k d.ell (t,z))^(β*a)*p (t,z)) volume ∧
      (∫ z, (originalVarianceApproximation d.T k d.ell (t,z))^(β*a)*p (t,z) ∂volume) ≤ U)
    (hm : ∀ᵐ t ∂compactTimeMeasure d.T,
      let p := d.periodicEntropyFamilyDensity hT 1 (by norm_num) initial k
      Integrable (fun z => (originalVarianceApproximation d.T k d.ell (t,z))^(-(β*b))*p (t,z)) volume ∧
      (∫ z, (originalVarianceApproximation d.T k d.ell (t,z))^(-(β*b))*p (t,z) ∂volume) ≤ N) :
    let g := d.classicalScalarCurve hT k 1 (by norm_num) initial
    let L := (d.periodicEntropyFamily hT 1 (by norm_num) initial).limit k
    let ϕ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Lx)
    let ψ := (volume : Measure ℝ).restrict (Icc 0 g.initial.Ly)
    ∀ᵐ t ∂activeTimeMeasure d.T,
      let p := fun z => L.density (t,z)
      let V := fun z => g.timeV (t,z)
      let q := fun x => g.q (t,x)
      let M := Calibration.conditionalMoment (ν := ψ) p V q
      let K := fun x => M x*Calibration.conditionalMoment (ν := ψ) p (fun z => (V z)⁻¹) q x-1
      Integrable (fun z => (V z/M z.1)^β*p z) (ϕ.prod ψ) ∧
      Integrable (fun z => ((V z/M z.1)⁻¹)^β*p z) (ϕ.prod ψ) ∧
      (∫ z, (V z/M z.1)^β*p z ∂ϕ.prod ψ) ≤ U^(1/a)*N^(1/b) ∧
      (∫ z, ((V z/M z.1)⁻¹)^β*p z ∂ϕ.prod ψ) ≤ U^(1/a)*N^(1/b) ∧
      (∀ᵐ x ∂ϕ, 0 ≤ K x) ∧
      Integrable (fun x => q x*(1+K x)^β) ϕ ∧
      Integrable (fun x => q x*(K x)^β) ϕ ∧
      (∫ x, q x*(1+K x)^β ∂ϕ) ≤ U^(1/a)*N^(1/b) ∧
      (∫ x, q x*(K x)^β ∂ϕ) ≤ U^(1/a)*N^(1/b) := by
  intro g L ϕ ψ
  let F := d.periodicEntropyFamily hT 1 (by norm_num) initial
  let S := F.systems k
  let hg := d.classicalScalarCurve_profile hT k 1 (by norm_num) initial
  have he : compactTimeMeasure d.T = activeTimeMeasure d.T := restrict_Ioc_eq_restrict_Icc.symm
  rw [he] at hp hm
  have hP0 := Measure.ae_ae_of_ae_prod
    (L.nonnegative.filter_mono (ae_mono (show (activeTimeMeasure d.T).prod (ϕ.prod ψ) ≤
      (volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly) from
        Measure.prod_mono Measure.restrict_le_self le_rfl)))
  let V := originalVarianceApproximation d.T k d.ell
  let c : ℝ × ℝ := (g.initial.Lx/2,g.initial.Ly/2)
  have hc : c=(driftTorusRadius k,driftTorusRadius k) := by
    change ((2*driftTorusRadius k)/2,(2*driftTorusRadius k)/2) = _
    congr 1 <;> ring
  have hV (t : ℝ) (z : ℝ × ℝ) : V (t,z-c) = g.timeV (t,z) := by
    change V (t,z-c) = (d.rectangleCoefficients k t).V z
    rw [(d.rectangleCoefficients_identification k t).2.2.2.1,hc]
    rfl
  filter_upwards [hp,hm,hP0,S.actual_timewise_conditional_budgets hg L β a b hβ hab]
    with t ht₁ ht₂ ht₀ ht
  have h₁ := (centered_slice_weight_transfer S L t (fun z => (V (t,z))^(β*a))).2
  have h₂ := (centered_slice_weight_transfer S L t (fun z => (V (t,z))^(-(β*b)))).2
  change _ = ∫ z, (V (t,z-c))^(β*a)*L.density (t,z) ∂ϕ.prod ψ at h₁
  change _ = ∫ z, (V (t,z-c))^(-(β*b))*L.density (t,z) ∂ϕ.prod ψ at h₂
  simp_rw [hV] at h₁ h₂
  simp_rw [Real.rpow_neg_eq_inv_rpow] at h₂ ht₂
  have hB₁ : (∫ z, (g.timeV (t,z))^(β*a)*L.density (t,z) ∂ϕ.prod ψ) ≤ U := by
    rw [← h₁]
    exact ht₁.2
  have hB₂ : (∫ z, ((g.timeV (t,z))⁻¹)^(β*b)*L.density (t,z) ∂ϕ.prod ψ) ≤ N := by
    rw [← h₂]
    exact ht₂.2
  have hi₁ : 0 ≤ ∫ z, (g.timeV (t,z))^(β*a)*L.density (t,z) ∂ϕ.prod ψ :=
    integral_nonneg_of_ae (ht₀.mono (fun z hz =>
      mul_nonneg (Real.rpow_nonneg ((g.coeff t).pV z).le _) hz))
  have hi₂ : 0 ≤ ∫ z, ((g.timeV (t,z))⁻¹)^(β*b)*L.density (t,z) ∂ϕ.prod ψ :=
    integral_nonneg_of_ae (ht₀.mono (fun z hz =>
      mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr ((g.coeff t).pV z).le) _) hz))
  have hB := mul_le_mul
    (Real.rpow_le_rpow hi₁ hB₁ (one_div_nonneg.mpr hab.pos.le))
    (Real.rpow_le_rpow hi₂ hB₂ (one_div_nonneg.mpr hab.symm.pos.le))
    (Real.rpow_nonneg hi₂ _) (Real.rpow_nonneg hU _)
  exact ⟨ht.1,ht.2.1,ht.2.2.1.trans hB,ht.2.2.2.1.trans hB,
    ht.2.2.2.2.1,ht.2.2.2.2.2.1,ht.2.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.1.trans hB,ht.2.2.2.2.2.2.2.2.trans hB⟩

end
end LSV.PositiveFactor.Scaffold
