/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.PeriodicProbabilityCurveExistence
import LSV.StrongExistence.ActualEntropyBookFields
import LSV.StrongExistence.ActualEntropyDensityL2

/-! Lemma 15.12 for every subsequential limit of the actual periodic Fourier
construction. The initial density, probability curve, marginal, conditional
moment and all entropy fields belong to the same selected limit. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace LSV.ClassicalSelectedFiniteDensitySequence

variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

local notation "μ" => activeRectMeasure g.T g.initial.Lx g.initial.Ly

/-- All the analytical conditions in Definition 15.11 hold on the same
subsequential Fourier limit, including the complete initial-boundary
entropy inequality and the book's definitions of the signed fields. -/
theorem _root_.DufetelleMath.MathematicalFinance.fourier_limit_entropy_admissibility (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    MemLp L.density 2 μ ∧
    MemLp (S.limitConditionalEntropy L) ∞ (activeTimeMeasure g.T) ∧
    ∃ (D Gx Gy : ℝ × (ℝ × ℝ) → ℝ),
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0) ∧
      MemLp (fun z => Real.sqrt (L.density z)) 2 μ ∧ MemLp Gx 2 μ ∧ MemLp Gy 2 μ ∧
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
        (fun z => Real.sqrt (L.density z)) Gx (1,0) ∧
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly
        (fun z => Real.sqrt (L.density z)) Gy (0,1) ∧
      (∀ᵐ t ∂activeTimeMeasure g.T,
        HasPeriodicIntervalWeakDerivative g.initial.Lx
          (fun x => g.limitConditionalMoment L.density (t,x))
          (fun x => g.limitConditionalMoment L.density (t,x) *
            (S.rawPriceDerivativeMean L D (t,x) - g.qx (t,x)/g.q (t,x) +
              S.limitCovarianceMeanField L (t,x)))) ∧
      (∀ᵐ t ∂activeTimeMeasure g.T,
        HasPeriodicIntervalWeakDerivative g.initial.Lx
          (fun x => Real.log (g.limitConditionalMoment L.density (t,x)))
          (fun x => S.rawPriceDerivativeMean L D (t,x)-g.qx (t,x)/g.q (t,x)+
            S.limitCovarianceMeanField L (t,x))) ∧
      let A := fun z : ℝ × (ℝ × ℝ) =>
        Real.sqrt (g.a (z.1,z.2.1)*S.actualPriceWeight L z)*
          (2*Gx z-S.rawPriceDerivativeMean L D (z.1,z.2.1)*Real.sqrt (L.density z))
      let B := fun z : ℝ × (ℝ × ℝ) => 2*g.timeEta (z.1,z.2.2)*Gy z
      let Tₚ := fun z : ℝ × (ℝ × ℝ) =>
        let tx := (z.1,z.2.1)
        let a := g.a tx
        let w := S.actualPriceWeight L z
        let c := g.qx tx/g.q tx+partialY g.a tx/a+1
        Real.sqrt (L.density z)*
          (-g.timeK z-Real.sqrt (a*w)*(g.timeLogX z-S.limitCovarianceMeanField L tx)/2+
            Real.sqrt (a*w)*c*(w⁻¹-1)/2)
      let Zₚ := fun z : ℝ × (ℝ × ℝ) => Real.sqrt (L.density z)*g.timeDriftRem (z.1,z.2.2)
      MemLp A 2 μ ∧ MemLp B 2 μ ∧ MemLp Tₚ 2 μ ∧ MemLp Zₚ 2 μ ∧
      ∀ (β : scalarCompactTests), tsupport (β : ℝ → ℝ) ⊆ Iio g.T →
        (∀ t ∈ Icc 0 g.T, 0 ≤ β t) →
        -(∫ t, deriv (β : ℝ → ℝ) t*S.limitConditionalEntropy L t ∂activeTimeMeasure g.T)-
          g.initial.conditionalEntropy*β 0+
          (∫ z, β z.1*((A z)^2+2*g.timeRho z*A z*B z+(B z)^2) ∂μ)/2 ≤
          ∫ z, β z.1*(A z*Tₚ z+B z*Zₚ z) ∂μ := by
  obtain ⟨r⟩ := S.actual_dissipation_representative_exists hg L
  obtain ⟨D,Gx,Gy,hD,hp,hx,hy,hX,hY,hA,hB⟩ := r.actual_entropy_book_gradients hg
  refine ⟨S.actual_entropy_density_memLp_two L,S.actual_conditional_entropy_memLp_top hg L,
    D,Gx,Gy,hD,hp,hx,hy,hX,hY,S.actual_conditional_moment_periodic_centered hg L D hD,
    S.actual_entropy_log_moment_weak hg L D hD,?_⟩
  intro A B Tₚ Zₚ
  have hc := r.full_entropy_signed_fields hg
  obtain ⟨⟨_,hT,_⟩,⟨_,hZ,_⟩⟩ := S.actual_full_entropy_sources_L2 L hg
  have hsrc := S.actual_entropy_sources_book hg L
  have h₁ : S.limitEntropyPriceSource L =ᵐ[μ] Tₚ := hsrc.mono (fun _ hz => hz.1)
  have h₂ : S.limitEntropyFactorSource L =ᵐ[μ] Zₚ := hsrc.mono (fun _ hz => hz.2)
  refine ⟨(memLp_congr_ae hA).mp hc.1,(memLp_congr_ae hB).mp hc.2.1,
    (memLp_congr_ae h₁).mp hT,(memLp_congr_ae h₂).mp hZ,?_⟩
  intro β hs hβ
  have h := r.actual_full_conditional_entropy_initial hg β hs hβ
  have hQ : (∫ z, β z.1*((r.fullEntropyPriceField z)^2+
      2*g.timeRho z*r.fullEntropyPriceField z*r.fullEntropyFactorField z+
      (r.fullEntropyFactorField z)^2) ∂μ) =
      ∫ z, β z.1*((A z)^2+2*g.timeRho z*A z*B z+(B z)^2) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hA,hB] with z hA hB
    rw [hA,hB]
  have hH : (∫ z, β z.1*(r.fullEntropyPriceField z*S.limitEntropyPriceSource L z+
      r.fullEntropyFactorField z*S.limitEntropyFactorSource L z) ∂μ) =
      ∫ z, β z.1*(A z*Tₚ z+B z*Zₚ z) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hA,hB,h₁,h₂] with z hA hB h₁ h₂
    rw [hA,hB,h₁,h₂]
  rwa [hQ,hH] at h

/-- The probability curve to which Lemma 15.12 applies is exactly the
narrowly continuous solution constructed in Chapter 13. -/
theorem lemma1512_law (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Continuous (S.torusLawReal hg L) ∧ S.torusLawReal hg L 0 = g.initialTorusLaw ∧
    (∀ t : ℝ, ∀ ht : t ∈ Icc 0 g.T,
      ProbabilityMeasure.map (S.torusLawReal hg L t) (fun z : UnitAddTorus (Fin 2) => z 0) =
        g.scalarTorusLaw ⟨t,ht⟩) ∧
    (∀ f : C(UnitAddTorus (Fin 2),ℝ),
      (fun t => ∫ z, f z ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))) =ᵐ[compactTimeMeasure g.T]
        (fun t => ∫ z, f (normalizedTorusPoint g.initial.Lx g.initial.Ly z)*L.density (t,z)
          ∂rectangleMeasure g.initial.Lx g.initial.Ly)) ∧
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → PeriodicXY φ g.initial.Lx g.initial.Ly →
    ∀ β β' : ℝ → ℝ, ∀ K : NNReal, LipschitzWith K β → Continuous β' →
      (∀ t, HasDerivAt β (β' t) t) → β g.T=0 →
      (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1*φ (w.1.2,w.2)*g.limitAssociatedDensity L.density w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
      (∫ w, g.limitGeneratorKernel L.density β φ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
      β 0*densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ=0 :=
  ⟨S.torusLawReal_continuous hg L,S.torusLawReal_initial_eq hg L,
    S.torusLawReal_price_marginal hg L,S.torusLawReal_occupation_moments hg L,
    S.actual_weak_identity_smooth_periodic hg L⟩

end LSV.ClassicalSelectedFiniteDensitySequence
