/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.JointRadon

/-!
# Price marginal and first conditional moment of the Radon–Nikodym density
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

open Compensation (Site)
open Rigidity (Admissible)
open Young (R S draw sizeBiased)
open V5 (dx dy)
open LSV.Interval (point Point measurable_point)
open FirstMoment.Projection (v mixed timesId multiplier)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))

variable (hac : L.spaceTime ≪ (D.model P).cylinder)

open LSV.Interval (PriceDensity)
variable (q : PriceDensity D.T ((D.target P).prices μ))


theorem price_transfer (g : Site → ℝ) :
    (Integrable g (base D P μ) ↔ Integrable (fun z => q.q z*g z) (D.model P).base) ∧
    (∫ z, g z ∂base D P μ) = ∫ z, q.q z*g z ∂(D.model P).base := by
  rw [Sequence.base_plane]
  exact Fisher.density_transfer q (Classical.choose_spec ((D.target P).coupling μ)).1 g

include hac

theorem density_moment {g : Cylinder → ℝ} {k : Site → ℝ}
    (hg : Integrable g L.spaceTime)
    (he : ∀ᵐ z ∂base D P μ, (∫ y, g (z,y) ∂L.barycentre z) = k z) :
    (fun z => ∫ y, g (z,y)*L.density (z,y) ∂ray) =ᵐ[(D.model P).base]
      fun z => q.q z*k z := by
  have hp : Integrable (fun w => g w*L.density w) (D.model P).cylinder :=
    ((integrable_toReal_rnDeriv_mul_iff hac).mpr hg).congr (ae_of_all _ fun _ => mul_comm ..)
  have hc := hg
  rw [← L.barycentre_eq] at hc
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hp.integral_prod_left
    ((price_transfer q k).1.mp (hc.integral_compProd.congr he)) ?_
  intro E hE _
  have hm : MeasurableSet ((Prod.fst : Cylinder → Site) ⁻¹' E) := measurable_fst hE
  have h₀ : (∫ z in E, ∫ y, g (z,y)*L.density (z,y) ∂ray ∂(D.model P).base) =
      ∫ w, (Prod.fst ⁻¹' E).indicator g w ∂L.spaceTime := by
    rw [← integral_toReal_rnDeriv_mul hac,← integral_indicator hE]
    refine Eq.trans ?_ (b := ∫ w, (Prod.fst ⁻¹' E).indicator (fun w =>
      g w*L.density w) w ∂(D.model P).cylinder) ?_
    · erw [integral_prod _ (hp.indicator hm)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ E <;> simp [indicator,hz]
      rfl
    · refine integral_congr_ae (ae_of_all _ fun w => ?_)
      by_cases hz : w.1 ∈ E <;> simp [indicator,hz,density,mul_comm]
  rw [h₀,← L.barycentre_eq,Measure.integral_compProd (hc.indicator hm)]
  have hu : (∫ z in E, q.q z*k z ∂(D.model P).base) =
      ∫ z, E.indicator k z ∂base D P μ := by
    rw [← integral_indicator hE,(price_transfer q _).2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ E <;> simp [indicator,hz]
  rw [hu]
  refine integral_congr_ae ?_
  filter_upwards [he] with z hz
  by_cases h : z ∈ E <;> simp [indicator,h,hz]

theorem density_marginal : Physical.marginal L.density =ᵐ[(D.model P).base] q.q := by
  have h := L.density_moment hac q (g := fun _ => 1) (k := fun _ => 1)
    (integrable_const _) (ae_of_all _ fun z => by simp)
  simpa only [one_mul,mul_one] using! h

theorem density_first : Physical.first L.density =ᵐ[(D.model P).base]
    fun z => q.q z * L.M hi z :=
  L.density_moment hac q (L.integrable hi) (L.conditional_mean hi)

end Young

end FirstMoment

end
end LSV.Calibration.CIR
