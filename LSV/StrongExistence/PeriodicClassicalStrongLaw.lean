/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PeriodicClassicalWeakLaw
import LSV.StrongExistence.PeriodicCalibratedLawUniqueness

/-! Section 15.9: strong realization of the positive classical comparator
on a prescribed Brownian basis. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace LSV.ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}

/-- The classical periodic comparator has a strong realization on any
Brownian basis carrying its initial joint law. All one-time laws and the
conditional moment are those of the given classical density. -/
theorem comparator_strong_realization
    (p : ClassicalCalibratedPeriodicSolution d T Lx Ly)
    (hT : 0 < T) [hx : Fact (0 < Lx)] [hy : Fact (0 < Ly)]
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx = Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly = Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p.density T Lx Ly)
    {ρmax : ℝ} (hρmax : ρmax < 1) (hρ : ∀ t ∈ Icc 0 T, ∀ z, |(d t).rho z| ≤ ρmax)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (Z : Ω → (AddCircle Lx × AddCircle Ly) × VectorPath T) (hZ : Measurable Z)
    (hZ₀ : Measurable[𝒢 ⟨0,le_rfl,hT.le⟩] (fun w => (Z w).1))
    (hZw : ∀ t, Measurable[𝒢 t] (fun w => (Z w).2 t))
    (hZinit : HasLaw (fun w => (Z w).1)
      (((p.cellLaw 0 ⟨le_rfl,hT.le⟩).map (rectangularTorusPoint Lx Ly)) : Measure _) ν)
    (hZinc : ∀ (s t : Icc (0 : ℝ) T) (hst : s ≤ t),
      let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
      Indep (𝒢 s) (MeasurableSpace.comap (fun w => (Z w).2 t-(Z w).2 s) inferInstance) ν ∧
        HasLaw (fun w => (Z w).2 t-(Z w).2 s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) ν)
    (hZU : FiniteHorizonBrownian T hT.le ν 𝒢 (fun t w => ((Z w).2 t).1))
    (hZV : FiniteHorizonBrownian T hT.le ν 𝒢 (fun t w => ((Z w).2 t).2)) :
    let D := horizonRecord T
    let c := p.comparatorTorusCoefficients hT perX perY hd hj
    ∃ G : (AddCircle Lx × AddCircle Ly) × VectorPath T →
        C(Icc (0 : ℝ) T, AddCircle Lx × AddCircle Ly), Measurable G ∧
      let Y := G ∘ Z
      let 𝒢c := relativeCompletedFiltration ν 𝒢
      (∀ᵐ w ∂ν, Y w ⟨0,le_rfl,hT.le⟩ = (Z w).1) ∧
      (∀ t, Measurable[𝒢c t] (fun w => Y w t)) ∧
      (∀ t : Icc (0 : ℝ) T, HasLaw (fun w => Y w t)
        (((p.cellLaw t.val t.2).map (rectangularTorusPoint Lx Ly)) : Measure _) ν) ∧
      D.HasTorusTwoDriverCoordinate hT.le
        (torusFixedMomentLogPrice c.a c.M c.v c.a_measurable c.M_measurable c.v_measurable)
        Prod.fst ν 𝒢c Y (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
      D.HasTorusTwoDriverCoordinate hT.le
        (torusFixedMomentFactor c.b c.η c.ρ c.b_measurable c.eta_measurable c.rho_measurable)
        Prod.snd ν 𝒢c Y (fun t w => ((Z w).2 t).1) (fun t w => ((Z w).2 t).2) ∧
      HasTorusConditionalPriceCalibration hT.le ν Y c.M c.v := by
  intro D c
  obtain ⟨P,hlaw,hS⟩ := p.exists_comparator_torus_equation hT perX perY hd hj hρmax hρ
  obtain ⟨W,hW₁,hW₂,hinc,hp,hf,hcal⟩ := hS
  let μ := (P : Measure (VectorPath T))
  let ℱ₀ := planarNaturalPathFiltration T
  let ℱ₁ := relativeCompletedFiltration μ ℱ₀
  let ℱ := relativeCompletedFiltration μ ℱ₁
  let X := torusPathProjection (T := T) Lx Ly
  have hX (t : Icc (0 : ℝ) T) : Measurable[ℱ t] (fun w => X w t) := by
    have H : Measurable[ℱ₀ t] (fun w : VectorPath T => w t) :=
      (Filtration.stronglyAdapted_natural
        (u := fun s (w : VectorPath T) => w s)
        (fun s => (by fun_prop : Continuous (fun w : VectorPath T => w s)).stronglyMeasurable) t).measurable
    exact ((rectangularTorusPoint_continuous Lx Ly).measurable.comp H).mono
      ((le_relativeCompletedFiltration μ ℱ₀ t).trans (le_relativeCompletedFiltration μ ℱ₁ t)) le_rfl
  have hXL (t : Icc (0 : ℝ) T) : HasLaw (fun w => X w t)
      (((p.cellLaw t.val t.2).map (rectangularTorusPoint Lx Ly)) : Measure _) μ := by
    refine ⟨((rectangularTorusPoint_continuous Lx Ly).measurable.comp
      (ContinuousMap.measurable_eval _)).aemeasurable,?_⟩
    exact congrArg (fun R : ProbabilityMeasure (AddCircle Lx × AddCircle Ly) => R.val) (hlaw t)
  let t₀ : Icc (0 : ℝ) T := ⟨0,le_rfl,hT.le⟩
  have hi : IdentDistrib (fun w => X w t₀) (fun w => (Z w).1) μ ν :=
    ⟨(hXL t₀).1,hZinit.1,(hXL t₀).2.trans hZinit.2.symm⟩
  have hr := p.comparatorFixedMomentRegularity hT perX perY hd hj c hρmax hρ
  obtain ⟨G,hG,hGdist,hG₀,hGY,hGp,hGf,hGcal⟩ := D.periodic_calibrated_strong_realization (hT := hT)
    c.a c.M c.a_measurable c.M_measurable c.v c.v_measurable
    (torusFixedMomentFactor c.b c.η c.ρ c.b_measurable c.eta_measurable c.rho_measurable)
    hr.localBounds μ ℱ X W hX hW₁ hW₂ hinc hp hf hcal ν 𝒢 Z hZ hZ₀ hZw hi hZinc hZU hZV
  refine ⟨G,hG,hG₀,hGY,fun t => ?_,hGp,hGf,hGcal⟩
  have H := hGdist.comp (ContinuousMap.measurable_eval t)
  exact ⟨H.aemeasurable_snd,H.map_eq.symm.trans (hXL t).2⟩

end LSV.ClassicalCalibratedPeriodicSolution
