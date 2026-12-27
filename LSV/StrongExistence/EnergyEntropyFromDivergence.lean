/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyDensityEndpoints
import LSV.StrongExistence.EnergyEntropyUnregularized
import LSV.StrongExistence.WeakRelativeSpatialPairing

/-! Fisher integrability and the unregularized balance follow from the
weak divergence equation once its coercive current is identified. -/

open MeasureTheory Set Filter LSV.CommonMarginal
open scoped ENNReal

noncomputable section

namespace LSV

/-- The weak energy equation, with a coercive quadratic current and
square-integrable weighted drifts, yields the actual entropy identity. -/
theorem periodic_energy_entropy_of_divergence {T Lx Ly : ℝ} (hT : 0 < T) (hx : 0 < Lx) (hy : 0 < Ly)
    (p Gx Gy Jx Jy Q Dx Dy : ℝ × (ℝ × ℝ) → ℝ) (p₀ : ℝ × ℝ → ℝ)
    (hp : MemLp p 2 (activeRectMeasure T Lx Ly)) (h₀ : MemLp p₀ 2 (rectangleMeasure Lx Ly))
    (np : 0 ≤ᵐ[activeRectMeasure T Lx Ly] p) (n₀ : 0 ≤ᵐ[rectangleMeasure Lx Ly] p₀)
    (hmass : ∀ᵐ t ∂activeTimeMeasure T, (∫ z, p (t,z) ∂rectangleMeasure Lx Ly)=∫ z, p₀ z ∂rectangleMeasure Lx Ly)
    (hX : MemLp Gx 2 (activeRectMeasure T Lx Ly)) (hY : MemLp Gy 2 (activeRectMeasure T Lx Ly))
    (hJx : MemLp Jx 2 (activeRectMeasure T Lx Ly)) (hJy : MemLp Jy 2 (activeRectMeasure T Lx Ly))
    (hwx : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p Gx (1,0))
    (hwy : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p Gy (0,1))
    (hw : TestsRealDivergenceFrom T Lx Ly p Jx Jy p₀)
    (iQ : Integrable Q (activeRectMeasure T Lx Ly)) {κ B : ℝ} (hκ : 0<κ)
    (hQ : ∀ᵐ w ∂activeRectMeasure T Lx Ly,
      κ*(Gx w^2+Gy w^2)≤Q w ∧ Q w≤B*(Gx w^2+Gy w^2))
    (mdx : AEMeasurable Dx (activeRectMeasure T Lx Ly))
    (mdy : AEMeasurable Dy (activeRectMeasure T Lx Ly))
    (idx : Integrable (fun w => Dx w^2*p w) (activeRectMeasure T Lx Ly))
    (idy : Integrable (fun w => Dy w^2*p w) (activeRectMeasure T Lx Ly))
    (hEq : ∀ᵐ w ∂activeRectMeasure T Lx Ly,
      (Gx w*Jx w+Gy w*Jy w)/2=Q w+p w*(Dx w*Gx w+Dy w*Gy w)) :
    ∃ U : ℝ → Lp ℝ 2 ((cellMeasure Lx).prod (cellMeasure Ly)),
      ContinuousOn U (Icc 0 T) ∧ (∀ᵐ z ∂rectangleMeasure Lx Ly, U 0 z=p₀ z) ∧
      (∀ᵐ t ∂activeTimeMeasure T, ∀ᵐ z ∂rectangleMeasure Lx Ly, U t z=p (t,z)) ∧
      Integrable (fun w => (Gx w^2+Gy w^2)/p w) (activeRectMeasure T Lx Ly) ∧
      Integrable (fun w => Q w/p w) (activeRectMeasure T Lx Ly) ∧
      Integrable (fun w => Dx w*Gx w) (activeRectMeasure T Lx Ly) ∧
      Integrable (fun w => Dy w*Gy w) (activeRectMeasure T Lx Ly) ∧
      ∀ t ∈ Icc 0 T,
        (∫ z, U t z*Real.log (U t z) ∂rectangleMeasure Lx Ly)-
          (∫ z, p₀ z*Real.log (p₀ z) ∂rectangleMeasure Lx Ly) =
            -(∫ w, Q w/p w+Dx w*Gx w+Dy w*Gy w ∂activeRectMeasure t Lx Ly) := by
  obtain ⟨U,hU,htr,hr,hlog⟩ := periodic_energy_logarithmic_test hT hx hy p Gx Gy Jx Jy p₀
    hp h₀ hX hY hJx hJy hwx hwy hw
  have ends := periodic_energy_density_endpoints hT hx hy U p _ hU np hr hmass
  have hz : ∀ᵐ z ∂activeRectMeasure T Lx Ly, p z=0 → Gx z=0 ∧ Gy z=0 := by
    filter_upwards [periodic_price_weak_derivative_zero_set hx hy p Gx hwx np,
      periodic_factor_weak_derivative_zero_set hx hy p Gy hwy np] with w h₁ h₂ h
    exact ⟨h₁ h,h₂ h⟩
  have E (t : ℝ) (ht : t∈Icc 0 T) :
      Integrable (fun w => (Gx w^2+Gy w^2)/p w) (activeRectMeasure t Lx Ly) ∧
      Integrable (fun w => Q w/p w) (activeRectMeasure t Lx Ly) ∧
      Integrable (fun w => Dx w*Gx w) (activeRectMeasure t Lx Ly) ∧
      Integrable (fun w => Dy w*Gy w) (activeRectMeasure t Lx Ly) ∧
      (∫ z, U t z*Real.log (U t z) ∂rectangleMeasure Lx Ly)-
        (∫ z, p₀ z*Real.log (p₀ z) ∂rectangleMeasure Lx Ly) =
          -(∫ w, Q w/p w+Dx w*Gx w+Dy w*Gy w ∂activeRectMeasure t Lx Ly) := by
    have hm : activeRectMeasure t Lx Ly ≤ activeRectMeasure T Lx Ly :=
      Measure.prod_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)) le_rfl
    obtain ⟨it,nt,htmass⟩ := ends t ht
    refine energyEntropy_unregularized_of_balance p₀ (U t) p Q Gx Gy Dx Dy hκ
      h₀ it n₀ nt htmass (hp.aemeasurable.mono_measure hm) (ae_mono hm np)
      (hX.mono_measure hm) (hY.mono_measure hm) (iQ.mono_measure hm)
      (mdx.mono_measure hm) (mdy.mono_measure hm) (idx.mono_measure hm) (idy.mono_measure hm)
      (ae_mono hm hQ) (ae_mono hm hz) ?_
    intro ε hε
    rw [hlog ε hε t ht]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_mono hm np,ae_mono hm hEq] with w hn he
    change 0 ≤ p w at hn
    rw [energyEntropyCurvature,max_eq_left hn,mul_div_assoc,he]
    ring
  obtain ⟨iF,iQ',iX',iY',_⟩ := E T ⟨hT.le,le_rfl⟩
  exact ⟨U,hU,htr,hr,iF,iQ',iX',iY',fun t ht => (E t ht).2.2.2.2⟩

end LSV
