/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.JointMoments

/-!
# From absolute continuity of the limiting occupation measure to calibrated weak paths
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


open Regularization.Family.Narrow.Joint (reference)

def curve : (reference D P μ q).Curve where
  ν := L.law
  p := L.density
  continuous := L.continuous.continuousOn
  start := L.start
  lives := L.lives
  price _ ht := L.toNarrow.price ht
  measurable := L.density_meas
  nonnegative := L.density_nonneg
  density := L.density_int
  weighted_density := L.density_weight hi hac
  marginal_eq := L.density_marginal hac q
  slices := L.density_slices hac

include hac q in
theorem density_mean : Physical.mean L.density =ᵐ[(D.model P).base] L.M hi := by
  have he : Physical.mean L.density =ᵐ[(D.model P).base]
      fun z => Physical.first L.density z / q.q z := (L.curve hi hac q).identify.1
  filter_upwards [he,L.density_first hi hac q,Sequence.Limit.dates D P] with z hz hs ht
  simp only [hz,hs,mul_div_cancel_left₀ _ (q.positive _ ht z.2).ne']

include hac q in
theorem density_action (φ : smoothCompactTests) :
    L.action hi φ =ᵐ[L.spaceTime] fun w => Physical.action D P L.density φ (LSV.Interval.point w) := by
  have hm : ∀ᵐ w ∂(D.model P).cylinder, Physical.mean L.density w.1 = L.M hi w.1 :=
    Measure.quasiMeasurePreserving_fst.ae (L.density_mean hi hac q)
  filter_upwards [hac.ae_le hm,L.in_clock,L.supported] with w he ht hy
  exact (Joint.raw_eq P φ (Ioc_subset_Icc_self ht) hy he.symm).symm

theorem curve_balance : (L.curve hi hac q).Balanced := by
  intro φ t ht
  rw [(L.curve hi hac q).rhs_eq φ ht]
  change V5.Tests.value φ (L.law t) = V5.Tests.value φ μ +
    ∫ w in Model.past t, Physical.action D P L.density φ w ∂(D.model P).occupation L.density
  rw [L.evolution hi φ ht,Model.occupation,L.density_law hac,
    setIntegral_map (show MeasurableSet (Model.past t) from measurable_fst measurableSet_Ioc)
      (Physical.action_measurable D P L.density_meas φ).aestronglyMeasurable
      measurable_point.aemeasurable]
  exact congrArg (V5.Tests.value φ μ + ·) (integral_congr_ae (ae_restrict_of_ae
    (L.density_action hi hac q φ)))

include hi hac in
theorem paths_of_ac (hx : Integrable (fun z => exp z.1) (μ : Measure (ℝ × ℝ))) :
    ∃ (B : Reference D P μ) (H : B.Curve) (Q : ProbabilityMeasure (Paths D.T)),
      H.ν = L.law ∧ H.p = L.density ∧ H.WeakSolution Q := by
  have hQ : V5.PriceEquation D.a D.T ((D.target P).prices μ) :=
    Classical.choose_spec ((D.target P).coupling μ)
  obtain ⟨q⟩ := LSV.Interval.priceDensity_of_kernel
    ((D.target P).elliptic.kernel D.pos.le) ((D.target P).gaussian hQ)
  obtain ⟨Q,hQ'⟩ := (L.curve hi hac q).weak_solution (L.curve_balance hi hac q) hx
  exact ⟨_,L.curve hi hac q,Q,rfl,rfl,hQ'⟩

end Young

end FirstMoment

end
end LSV.Calibration.CIR
