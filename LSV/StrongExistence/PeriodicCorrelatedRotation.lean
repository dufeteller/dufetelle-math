/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.Proposition151
import LSV.StrongExistence.PeriodicConditionalLaw

/-! The price-first rotation applies to a weak torus equation on its
original probability basis. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

noncomputable section

namespace LSV

/-- The factor row of (15.1) on the torus. -/
def torusFixedMomentFactor {Lx Ly : ℝ} (b η : ℝ × AddCircle Ly → ℝ)
    (ρ : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ)
    (hb : Measurable b) (hη : Measurable η) (hρ : Measurable ρ) : TorusTwoDriverCoefficients Lx Ly where
  drift := fun z => b (z.1,z.2.2)
  diffusion₁ := fun z => η (z.1,z.2.2)*ρ z
  diffusion₂ := fun z => η (z.1,z.2.2)*Real.sqrt (1-(ρ z)^2)
  drift_measurable := by fun_prop
  diffusion₁_measurable := by fun_prop
  diffusion₂_measurable := by fun_prop

namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
  {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in
/-- The book's regularity hypotheses on the periodic coefficients imply
the stopped planar bounds required by the torus realization. -/
theorem periodic_fixedMoment_local_bounds
    (a M : ℝ × AddCircle Lx → ℝ) (b η : ℝ × AddCircle Ly → ℝ)
    (v ρ : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hb : Measurable b) (hη : Measurable η)
    (hv : Measurable v) (hρ : Measurable ρ)
    (r : FixedMomentRegularity d.T
      (fun z => a (z.1,(z.2 : AddCircle Lx))) (fun z => M (z.1,(z.2 : AddCircle Lx)))
      (fun z => b (z.1,(z.2 : AddCircle Ly))) (fun z => η (z.1,(z.2 : AddCircle Ly)))
      (fun z => v (z.1,rectangularTorusPoint Lx Ly z.2)) (fun z => ρ (z.1,rectangularTorusPoint Lx Ly z.2))) :
    PlanarLocalOneSidedBounds d.T (torusFixedMomentLogPrice a M v ha hM hv).lift
      (torusFixedMomentFactor b η ρ hb hη hρ).lift :=
  r.localBounds

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in
private theorem torus_lift_single_integral
    {L : ℝ} (g : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ)
    (i : AddCircle Lx × AddCircle Ly → AddCircle L)
    (j : ℝ × ℝ → ℝ) (hj : Continuous j)
    (hi : ∀ z, i (rectangularTorusPoint Lx Ly z) = (j z : AddCircle L))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly)} (P : Ω → VectorPath d.T)
    (hP : ∀ w, torusPathProjection Lx Ly (P w) = X w)
    (J : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hJ₀ : ∀ᵐ w ∂μ, J w ⟨0,le_rfl,hT.le⟩ = 0)
    (hD : ∀ S : VectorPath d.T, IntegrableOn
      (fun s => g (s,rectangularTorusPoint Lx Ly (S (scalarTimeClamp d.T hT.le s)))) (Ioc 0 d.T))
    (h : ∀ᵐ ξ ∂μ, ∀ t, i (X ξ t) = i (X ξ ⟨0,le_rfl,hT.le⟩) +
      (J ξ t : AddCircle L) + (↑(∫ s in Ioc 0 t.val,g (s,X ξ (scalarTimeClamp d.T hT.le s))) : AddCircle L)) :
    ∀ᵐ ξ ∂μ, ∀ t, j (P ξ t) = j (P ξ ⟨0,le_rfl,hT.le⟩) + J ξ t +
      planarPathCoefficientIntegral (fun z => g (z.1,rectangularTorusPoint Lx Ly z.2)) d.T hT.le t.val (P ξ) := by
  let t₀ : Icc (0 : ℝ) d.T := ⟨0,le_rfl,hT.le⟩
  have he (ξ : Ω) (t : Icc (0 : ℝ) d.T) :
      rectangularTorusPoint Lx Ly (P ξ t) = X ξ t :=
    congrArg (fun z : C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly) => z t) (hP ξ)
  filter_upwards [h,hJ₀] with ξ hEq h₀ t
  let D (t : Icc (0 : ℝ) d.T) := planarPathCoefficientIntegral
    (fun z => g (z.1,rectangularTorusPoint Lx Ly z.2)) d.T hT.le t.val (P ξ)
  have hc : Continuous D := by
    exact (intervalIntegral.continuousOn_primitive
      ((hD (P ξ)).congr_set_ae (Ioc_ae_eq_Icc (μ := volume)).symm)).domRestrict
  let F : C(Icc (0 : ℝ) d.T, ℝ) := ⟨fun s => j (P ξ s),hj.comp (P ξ).continuous⟩
  let G : C(Icc (0 : ℝ) d.T, ℝ) := ⟨fun s => F t₀ + J ξ s + D s,
    (continuous_const.add (J ξ).continuous).add hc⟩
  have heq : F = G := by
    apply circlePathLift_unique (L := L) hT F G
    · ext u : 1
      change ((j (P ξ u)) : AddCircle L) = (↑(F t₀ + J ξ u + D u) : AddCircle L)
      have hs (s : Icc (0 : ℝ) d.T) : (j (P ξ s) : AddCircle L) = i (X ξ s) := by rw [← hi,he]
      rw [AddCircle.coe_add,AddCircle.coe_add,hs,show (↑(F t₀) : AddCircle L) = i (X ξ t₀) from hs t₀]
      simpa only [D,planarPathCoefficientIntegral,he] using hEq u
    · change F t₀ = F t₀+J ξ t₀+D t₀
      rw [show J ξ t₀ = 0 from h₀]
      simp [D,t₀,planarPathCoefficientIntegral]
  exact congrArg (fun z : C(Icc (0 : ℝ) d.T, ℝ) => z t) heq

set_option maxHeartbeats 4200000 in
/-- Rotate a weak torus solution written with the original correlated
noises. The two equations (15.1) then hold for the same torus process. -/
theorem periodic_correlated_price_first_rotation
    (a M : ℝ × AddCircle Lx → ℝ) (b η : ℝ × AddCircle Ly → ℝ)
    (v ρ : ℝ × (AddCircle Lx × AddCircle Ly) → ℝ)
    (ha : Measurable a) (hM : Measurable M) (hb : Measurable b) (hη : Measurable η)
    (hv : Measurable v) (hρ : Measurable ρ)
    (r : FixedMomentRegularity d.T
      (fun z => a (z.1,(z.2 : AddCircle Lx))) (fun z => M (z.1,(z.2 : AddCircle Lx)))
      (fun z => b (z.1,(z.2 : AddCircle Ly))) (fun z => η (z.1,(z.2 : AddCircle Ly)))
      (fun z => v (z.1,rectangularTorusPoint Lx Ly z.2)) (fun z => ρ (z.1,rectangularTorusPoint Lx Ly z.2)))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly))
    (hX : ∀ t, Measurable[ℱ t] (fun w => X w t))
    (A B J K : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hA : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => A w t))
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ (fun t w => B w t))
    (hAB : Martingale (fun t w => A w t*B w t - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun s z => ρ (s.val,X z s))) t w) ℱ μ)
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => A w t)
      (d.progressiveRealExtension hT.le (fun t w =>
        (torusFixedMomentLogPrice a M v ha hM hv).diffusion₁ (t.val,X w t))) J)
    (hK : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ (fun t w => B w t)
      (d.progressiveRealExtension hT.le (fun t w => η (t.val,(X w t).2))) K)
    (hEq : ∀ᵐ w ∂μ, ∀ t,
      (X w t).1 = (X w ⟨0,le_rfl,hT.le⟩).1 + (J w t : AddCircle Lx) +
        (↑(∫ s in Ioc 0 t.val,(torusFixedMomentLogPrice a M v ha hM hv).drift
          (s,X w (scalarTimeClamp d.T hT.le s))) : AddCircle Lx) ∧
      (X w t).2 = (X w ⟨0,le_rfl,hT.le⟩).2 + (K w t : AddCircle Ly) +
        (↑(∫ s in Ioc 0 t.val,b (s,(X w (scalarTimeClamp d.T hT.le s)).2)) : AddCircle Ly)) :
    let ℱc := relativeCompletedFiltration μ ℱ
    ∃ W : Ω → VectorPath d.T, (∀ w t, (W w t).1 = A w t) ∧
      FiniteHorizonBrownian d.T hT.le μ ℱc (fun t w => (W w t).1) ∧
      FiniteHorizonBrownian d.T hT.le μ ℱc (fun t w => (W w t).2) ∧
      (∀ (s t : Icc (0 : ℝ) d.T) (hst : s ≤ t),
        let δ : ℝ≥0 := ⟨t.val-s.val,sub_nonneg.mpr hst⟩
        Indep (ℱc s) (MeasurableSpace.comap (fun w => W w t-W w s) inferInstance) μ ∧
        HasLaw (fun w => W w t-W w s) ((gaussianReal 0 δ).prod (gaussianReal 0 δ)) μ) ∧
      d.HasTorusTwoDriverCoordinate hT.le (torusFixedMomentLogPrice a M v ha hM hv) Prod.fst μ ℱc X
        (fun t w => (W w t).1) (fun t w => (W w t).2) ∧
      d.HasTorusTwoDriverCoordinate hT.le (torusFixedMomentFactor b η ρ hb hη hρ) Prod.snd μ ℱc X
        (fun t w => (W w t).1) (fun t w => (W w t).2) := by
  intro ℱc
  let : Fact (0 ≤ d.T) := ⟨hT.le⟩
  let p := torusFixedMomentLogPrice a M v ha hM hv
  let f := torusFixedMomentFactor b η ρ hb hη hρ
  have hreg : PlanarLocalOneSidedBounds d.T p.lift f.lift := r.localBounds
  obtain ⟨P,hP,hπ⟩ := exists_adapted_torusPathLift hT ℱ X hX
  have he (w : Ω) (t : Icc (0 : ℝ) d.T) : rectangularTorusPoint Lx Ly (P w t) = X w t :=
    congrArg (fun z : C(Icc (0 : ℝ) d.T, AddCircle Lx × AddCircle Ly) => z t) (hπ w).1
  have hp := torus_lift_single_integral (hT := hT) p.drift Prod.fst Prod.fst continuous_fst (fun _ => rfl)
    P (fun w => (hπ w).1) J hJ.initial_zero (hreg.integrable_drift hT.le p.lift (fun _ _ _ h => h.1))
    (hEq.mono fun _ hw t => (hw t).1)
  have hf := torus_lift_single_integral (hT := hT) f.drift Prod.snd Prod.snd continuous_snd (fun _ => rfl)
    P (fun w => (hπ w).1) K hK.initial_zero (hreg.integrable_drift hT.le f.lift (fun _ _ _ h => h.2))
    (hEq.mono fun _ hw t => (hw t).2)
  have heX (w : Ω) (t : Icc (0 : ℝ) d.T) : ((P w t).1 : AddCircle Lx) = (X w t).1 :=
    congrArg Prod.fst (he w t)
  have heY (w : Ω) (t : Icc (0 : ℝ) d.T) : ((P w t).2 : AddCircle Ly) = (X w t).2 :=
    congrArg Prod.snd (he w t)
  obtain ⟨W,hW,hU,hV,hinc,hp',hf'⟩ := d.arbitrary_fixedMoment_price_first_rotation (hT := hT)
    _ _ _ _ _ _ r.a_measurable r.moment_measurable r.drift_measurable r.eta_measurable
    r.variance_measurable r.correlation_measurable r.rhoMax r.rhoMax_nonneg r.rhoMax_lt_one
    r.correlation_bound μ ℱ P (fun t => (hP t).stronglyMeasurable) A B hA hB
    (by simpa only [he] using hAB) J K
    (by simpa only [fixedMomentVariance,he,heX,torusFixedMomentLogPrice] using hJ)
    (by simpa only [heY] using hK)
    ((hp.and hf).mono fun _ hw t => ⟨hw.1 t,hw.2 t⟩)
  have hproj : torusPathProjection Lx Ly ∘ P = X := funext (fun w => (hπ w).1)
  refine ⟨W,hW,hU,hV,hinc,?_,?_⟩
  · rw [← hproj]
    exact (show d.HasTwoDriverCoordinate hT.le p.lift Prod.fst μ ℱc P
      (fun t w => (W w t).1) (fun t w => (W w t).2) from hp').to_torus (hT := hT) p Prod.fst Prod.fst (fun _ => rfl)
  · rw [← hproj]
    exact (show d.HasTwoDriverCoordinate hT.le f.lift Prod.snd μ ℱc P
      (fun t w => (W w t).1) (fun t w => (W w t).2) from hf').to_torus (hT := hT) f Prod.snd Prod.snd (fun _ => rfl)

end OriginalLSVCoefficientValues
end LSV
