/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ExponentialPrice
import LSV.Calibration.CIR.DriverCovariance

/-!
# Preserving the price Brownian motion for time-only correlation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Point cylinderPoint measurable_cylinderPoint Clock LinearCurve sliceAverage
  testDx testDy)
open scoped ContDiff
open V5 (dx dy)
namespace Limit
variable {F} (h : F.Limit)

open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (pathHorizon timeOccupation Diffusion martingale_version)
variable {L : ProbabilityMeasure (Paths D.T)}

open V5 (along Signal state_adapted along_measurable)

open OriginalLSVCoefficientValues
open LSV.Interval (integral_version martingale_completed)

namespace WeakSDE
variable {h} (S : h.WeakSDE L)


include S in
theorem price_first (hs : h.WeakSolution L)
    (ht : ∀ t ∈ Icc 0 D.T, ∀ x, D.ρ (t,x) = D.ρ (t,0)) :
    ∃ U, h.Source L (.price ht) U ∧ ∀ z t, (U z t).1 = S.W z t := by
  let ℱ := natural D L
  let H := pathHorizon D.T
  have hc : relativeCompletedFiltration (L : Measure _) ℱ = ℱ :=
    relativeCompletedFiltration_idempotent _ _
  let r := fun z : Point => D.ρ (z.1,0)
  have hr : Measurable r := D.measurable.comp (measurable_fst.prodMk measurable_const)
  have hrot := V5.price_first_rotation (d := H) (hT := D.pos) (Ω := Paths D.T)
    D.a (Physical.mean h.p) (fun z => P.drift z.2) (fun z => P.σ*√z.2)
    (fun z => z.2.2) r D.H.measurable (Physical.mean_measurable h.measurable)
    (by unfold Parameters.drift; fun_prop) (by fun_prop) measurable_snd.snd hr
    (fun t h₁ _ => (D.bound t h₁ 0).trans_lt D.strict)
    (L : Measure (Paths D.T)) ℱ id S.adapted S.W S.B
    S.priceBrownian S.factorBrownian (S.correlated r hr (fun t h₁ z => ht t h₁ z.1))
    S.priceIntegral S.factorIntegral S.price_integral S.factor_integral (by
      filter_upwards [S.equations,S.log_equation] with z hz he t
      refine ⟨he t,?_⟩
      exact (hz t).2.trans (add_right_comm ..))
  dsimp only at hrot
  erw [hc] at hrot
  obtain ⟨U,hu,h₁,h₂,hvec,hprice,hfactor⟩ := hrot
  refine ⟨U,⟨hs,⟨h₁,h₂,fun s t hst => (hvec s t hst).1,fun s t hst => (hvec s t hst).2⟩,
    ?_,hfactor,?_⟩,hu⟩
  · have he : h.logRow (.price ht) = fixedMomentLogPrice D.a (Physical.mean h.p)
        (fun z => z.2.2) D.H.measurable (Physical.mean_measurable h.measurable)
          measurable_snd.snd := by
      simp only [logRow,Convention.e,mul_one,one_pow,sub_self,sqrt_zero,mul_zero]
      rfl
    unfold DrivenPrice
    rw [he]
    exact hprice
  obtain ⟨K,hK,h₀⟩ := V5.brownian_zero_local_integral (d := H) (hT := D.pos) hc _ h₂
    (fun o => continuous_snd.comp (U o).continuous)
  obtain ⟨J,hJ,hE⟩ := S.exponential_integral hs.nonnegative
  refine ⟨J,K,?_,?_,?_⟩
  · simp only [cashRow,Convention.e,mul_one]
    have he : (fun t (z : Paths D.T) => (U z t).1) = (fun t z => S.W z t) :=
      funext fun t => funext fun z => hu z t
    erw [he]
    exact hJ
  · simp only [cashRow,Convention.e,one_pow,sub_self,sqrt_zero,mul_zero]
    exact hK
  filter_upwards [h₀,hE] with o h0 he t
  simpa [cashRow,planarPathCoefficientIntegral,h0] using he t

end WeakSDE

end Limit

end Sequence

end
end LSV.Calibration.CIR
