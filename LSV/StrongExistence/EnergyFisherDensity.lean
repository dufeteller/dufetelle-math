/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.EnergyConditionalMoment
import LSV.WeakTorusCoordinateSwap

/-! The Fisher integral obtained by the logarithmic test gives the
weak square-root gradients required in Definition 15.11. -/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace LSV

/-- The square-root derivative contains a quarter of the corresponding
Fisher integrand, including at a zero of the density. -/
theorem rootGradient_half_sq (u g : ℝ) (hu : 0 ≤ u) :
    (rootGradient (1/2) u g)^2=(g^2/u)/4 := by
  unfold rootGradient
  rw [show (1/2:ℝ)-1 = -(1/2) by norm_num,Real.rpow_neg hu,← Real.sqrt_eq_rpow]
  ring_nf
  rw [inv_pow,Real.sq_sqrt hu]
  ring

/-- A periodic energy density with finite Fisher integrals has the
square-root fields of Definition 15.11, with the original density. -/
def CalibratedDensityFields.toFisherDensity {T Lx Ly : ℝ} (p : CalibratedDensityFields)
    (hx : 0 < Lx) (hy : 0 < Ly)
    (hp : MemLp p.density 2 (activeRectMeasure T Lx Ly))
    (hn : 0 ≤ᵐ[activeRectMeasure T Lx Ly] p.density)
    (hX : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.priceDerivative (1,0))
    (hY : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p.density p.factorDerivative (0,1))
    (hFx : Integrable (fun w => p.priceDerivative w^2/p.density w) (activeRectMeasure T Lx Ly))
    (hFy : Integrable (fun w => p.factorDerivative w^2/p.density w) (activeRectMeasure T Lx Ly)) :
    PeriodicFisherDensity T Lx Ly := by
  let G := fun (g : ℝ × (ℝ × ℝ) → ℝ) w => rootGradient (1/2) (p.density w) (g w)
  have hL (g : ℝ × (ℝ × ℝ) → ℝ) (hg : Integrable g (activeRectMeasure T Lx Ly))
      (hF : Integrable (fun w => g w^2/p.density w) (activeRectMeasure T Lx Ly)) :
      MemLp (G g) 2 (activeRectMeasure T Lx Ly) := by
    have hm : AEStronglyMeasurable (G g) (activeRectMeasure T Lx Ly) := by
      unfold G rootGradient
      exact ((aestronglyMeasurable_const.mul
        (hp.aemeasurable.pow aemeasurable_const).aestronglyMeasurable).mul
          hg.aestronglyMeasurable)
    exact (memLp_two_iff_integrable_sq hm).2
      ((hF.div_const 4).congr (hn.mono (fun w h => (rootGradient_half_sq _ _ h).symm)))
  have lx := hL _ hX.2.1 hFx
  have ly := hL _ hY.2.1 hFy
  have xzero := periodic_price_weak_derivative_zero_set hx hy p.density p.priceDerivative hX hn
  have yzero := periodic_factor_weak_derivative_zero_set hx hy p.density p.factorDerivative hY hn
  refine ⟨p.density,G p.priceDerivative,G p.factorDerivative,hn,hp,lx,ly,?_,?_⟩
  · simpa only [Real.sqrt_eq_rpow] using periodic_price_root_chain T Lx Ly hx hy
      p.density p.priceDerivative (1/2) hX hn xzero (by norm_num) (by norm_num) (lx.integrable (by norm_num))
  · simpa only [Real.sqrt_eq_rpow] using periodic_factor_root_chain T Lx Ly hx hy
      p.density p.factorDerivative (1/2) hY hn yzero (by norm_num) (by norm_num) (ly.integrable (by norm_num))

end LSV
