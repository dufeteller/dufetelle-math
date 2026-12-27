/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.WeakRelativeFibreRate
import LSV.StrongExistence.PeriodicEntropyScalarProjection

/-! From the factor-fibre comparison to the initial relative entropy
bound on the time interval. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace LSV

/-- The nonnegative temporal test preserves a bound on every
time-price fibre outside the same negligible set. -/
theorem integral_weighted_factor_fibre_le {T Lx Ly : ℝ} (F G : ℝ × (ℝ × ℝ) → ℝ)
    (β : ℝ → ℝ) (cβ : Continuous β) (hβ : ∀ t, 0 ≤ β t)
    (hF : Integrable F (activeRectMeasure T Lx Ly))
    (hG : Integrable G (activeRectMeasure T Lx Ly))
    (hFG : ∀ᵐ tx ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, F (tx.1,(tx.2,y))) ≤ ∫ y in Icc 0 Ly, G (tx.1,(tx.2,y))) :
    (∫ w, β w.1*F w ∂activeRectMeasure T Lx Ly) ≤
      ∫ w, β w.1*G w ∂activeRectMeasure T Lx Ly := by
  let e := measurePreserving_prodAssoc (activeTimeMeasure T) (volume.restrict (Icc 0 Lx))
    (volume.restrict (Icc 0 Ly))
  have cx : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => β w.1) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) :=
    (cβ.comp continuous_fst).continuousOn
  have iF := integrable_cylinder_continuousOn_mul cx hF
  have iG := integrable_cylinder_continuousOn_mul cx hG
  rw [integral_activeRect_as_factor_fibres _ iF,integral_activeRect_as_factor_fibres _ iG]
  refine integral_mono_ae (e.integrable_comp_of_integrable iF).integral_prod_left
    (e.integrable_comp_of_integrable iG).integral_prod_left ?_
  refine hFG.mono ?_
  intro tx hx
  change (∫ y in Icc 0 Ly, β tx.1*F (tx.1,(tx.2,y))) ≤ ∫ y in Icc 0 Ly, β tx.1*G (tx.1,(tx.2,y))
  rw [integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hx (hβ tx.1)

namespace ClassicalCalibratedPeriodicSolution

variable {d : ℝ → PeriodicLSVCoefficients} {T Lx Ly : ℝ}
  (p₂ : ClassicalCalibratedPeriodicSolution d T Lx Ly) (p₁ : PeriodicFisherDensity T Lx Ly)

/-- The weak relative current inequality and its initial value
give the book's exponential bound after fibrewise absorption. -/
theorem weak_relative_entropy_bound_of_current_initial_balance (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (perX : ∀ t ∈ Icc 0 T, (d t).Lx=Lx) (perY : ∀ t ∈ Icc 0 T, (d t).Ly=Ly)
    (hd : SmoothPeriodicCoefficientFamily d T) (hj : ContinuousSpatialJet p₂.density T Lx Ly)
    {a₀ a₁ v₀ v₁ ρstar : ℝ} (ha₀ : 0 < a₀) (hv₀ : 0 < v₀) (hρstar : ρstar < 1)
    (ha : ∀ᵐ tx ∂activePriceMeasure T Lx, (d tx.1).a tx.2 ∈ Icc a₀ a₁)
    (hv : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, (d w.1).V w.2 ∈ Icc v₀ v₁)
    (hρ : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂activeRectMeasure T Lx Ly, |(d w.1).rho w.2| ≤ ρstar)
    (hq : ∀ᵐ tx ∂activePriceMeasure T Lx,
      marginal Ly (fun z => p₁.density (tx.1,z)) tx.2=p₂.price tx)
    (p₀ : ℝ × ℝ → ℝ) :
    let V := fun w : ℝ × (ℝ × ℝ) => (d w.1).V w.2
    let Vx := fun w : ℝ × (ℝ × ℝ) => partialX (d w.1).V w.2
    let q := p₂.price
    let qx := fun tx : ℝ × ℝ => deriv (fun x => q (tx.1,x)) tx.2
    let M := p₁.varianceMoment V q
    let mLog := p₁.varianceMomentLogDerivative V Vx q qx
    let S := fun tx => qx tx/q tx
    let n := p₁.tiltedVarianceLogDerivative V Vx
    let F := p₂.weakRelativeCurrentWork p₁ M S mLog n
    let R := fun t => ∫ z, p₁.density (t,z)*Real.log (p₁.density (t,z)/p₂.density (t,z)) ∂rectangleMeasure Lx Ly
    let R₀ := ∫ z, p₀ z*Real.log (p₀ z/p₂.density (0,z)) ∂rectangleMeasure Lx Ly
    Integrable F (activeRectMeasure T Lx Ly) →
    (∀ β : scalarCompactTests, tsupport (β : ℝ → ℝ) ⊆ Iio T → (∀ t, 0 ≤ β t) →
      -(∫ t, deriv (β : ℝ → ℝ) t*R t ∂activeTimeMeasure T)-R₀*β 0 ≤
        ∫ w, β w.1*F w ∂activeRectMeasure T Lx Ly) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂activeTimeMeasure T,
      R t ≤ R₀*Real.exp (C*(∫ s in 0..t, (p₂.relativeComparisonBound s)^2)) := by
  intro V Vx q qx M mLog S n F R R₀ iF h
  obtain ⟨C,hC,hRate⟩ := p₂.weak_relative_fibre_rate p₁ hT hx hy perX perY hd hj ha₀ hv₀ hρstar ha hv hρ hq
  let μ := activeRectMeasure T Lx Ly
  let L := fun w : ℝ × (ℝ × ℝ) => p₁.density w*Real.log (p₁.density w/p₂.density w)
  let k := fun t => C*(p₂.relativeComparisonBound t)^2
  let G := fun w : ℝ × (ℝ × ℝ) => k w.1*L w
  have iL : Integrable L μ := (p₂.weak_relative_entropy_integrable p₁ hT.le hx.le hy).2
  have ck : ContinuousOn k (Icc 0 T) :=
    ((p₂.relativeComparisonBound_regular hT hx.le hy.le hd hj).1.pow 2).const_mul C
  have ck' : ContinuousOn (fun w : ℝ × (ℝ × ℝ) => k w.1) (Icc 0 T ×ˢ (Icc 0 Lx ×ˢ Icc 0 Ly)) :=
    ck.comp continuous_fst.continuousOn (fun _ hw => hw.1)
  have iG : Integrable G μ := integrable_cylinder_continuousOn_mul ck' iL
  have hFG : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure T Lx,
      (∫ y in Icc 0 Ly, F (tx.1,(tx.2,y)))≤∫ y in Icc 0 Ly, G (tx.1,(tx.2,y)) := by
    refine hRate.mono ?_
    intro tx ht
    change (∫ y in Icc 0 Ly, F (tx.1,(tx.2,y)))≤∫ y in Icc 0 Ly, k tx.1*L (tx.1,(tx.2,y))
    rw [integral_const_mul]
    exact ht
  refine ⟨C,hC,p₂.weak_relative_entropy_of_initial_rate hT hx hy hd hj p₁ p₀ C hC ?_⟩
  intro β hs hβ
  have cβ : Continuous (β : ℝ → ℝ) := β.property.1.continuous
  have h₁ := h β hs hβ
  have h₂ := integral_weighted_factor_fibre_le F G β cβ hβ iF iG hFG
  have h₃ : (∫ w, β w.1*G w ∂μ)=∫ t, (k t*R t)*β t ∂activeTimeMeasure T := by
    have i : Integrable (fun w : ℝ × (ℝ × ℝ) => β w.1*G w)
        ((activeTimeMeasure T).prod (rectangleMeasure Lx Ly)) :=
      integrable_cylinder_continuousOn_mul (cβ.comp continuous_fst).continuousOn iG
    change (∫ w, β w.1*G w ∂(activeTimeMeasure T).prod (rectangleMeasure Lx Ly))=_
    rw [integral_prod _ i]
    apply integral_congr_ae
    refine ae_of_all _ (fun t => ?_)
    change (∫ z, β t*(k t*L (t,z)) ∂rectangleMeasure Lx Ly)=_
    rw [integral_const_mul,integral_const_mul]
    change β t*(k t*R t)=_
    ring
  change -(∫ t, R t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T)-R₀*β 0 ≤
    ∫ t, (k t*R t)*β t ∂activeTimeMeasure T
  have h' : (∫ t, R t*deriv (β : ℝ → ℝ) t ∂activeTimeMeasure T)=
      (∫ t, deriv (β : ℝ → ℝ) t*R t ∂activeTimeMeasure T) :=
    integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
  rw [h',← h₃]
  exact h₁.trans h₂

end ClassicalCalibratedPeriodicSolution
end LSV
