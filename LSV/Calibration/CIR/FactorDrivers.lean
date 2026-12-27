/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ExponentialPrice
import LSV.Calibration.CIR.DriverCovariance
import LSV.StrongExistence.ArbitraryFactorFirstRotation

/-!
# Preserving the CIR Brownian motion for price-dependent correlation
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


theorem factor_first (hs : h.WeakSolution L) :
    ∃ U, h.Source L .factor U ∧ ∀ z t, (U z t).1 = S.B z t := by
  let ℱ := natural D L
  let H := pathHorizon D.T
  have hc : relativeCompletedFiltration (L : Measure _) ℱ = ℱ :=
    relativeCompletedFiltration_idempotent _ _
  have hr : 0 ≤ D.cap := (abs_nonneg _).trans (D.bound 0 ⟨le_rfl,D.pos.le⟩ 0)
  obtain ⟨A,hA,hE⟩ := S.exponential_integral hs.nonnegative
  have hrot := arbitrary_exponential_factor_first_rotation (d := H) (hT := D.pos)
    (L : Measure (Paths D.T)) ℱ id S.adapted S.W S.B
    S.priceBrownian S.factorBrownian D.a (Physical.mean h.p)
    (fun z => P.drift z.2) (fun z => P.σ*√z.2) (fun z => z.2.2)
    (D.data P).rho D.H.measurable (Physical.mean_measurable h.measurable)
    (by unfold Parameters.drift; fun_prop) (by fun_prop) measurable_snd.snd (D.data P).mrho
    D.cap hr D.strict (fun t ht z => D.bound t ht z.1)
    (S.correlated _ (D.data P).mrho (fun _ _ _ => rfl)) A S.factorIntegral
    hA S.factor_integral (by
      filter_upwards [hE,S.equations] with z he hz t
      exact ⟨he t,(hz t).2⟩)
  dsimp only at hrot
  erw [hc] at hrot
  obtain ⟨U,hu,h₁,h₂,hvec,hsde,hlog⟩ := hrot
  have hm := Physical.entries_measurable D P h.p h.measurable 0
  obtain ⟨I,J,hI,hJ,_,hprice⟩ := hlog (fun z => -Physical.price D h.p z/2)
    (fun z => √(Physical.price D h.p z)) hm.sqrt ⟨S.priceIntegral,S.price_integral,by
      filter_upwards [S.integrable] with z hz
      exact hz.1.neg.div_const 2,by
      filter_upwards [S.log_equation] with z hz t
      exact (hz t).trans (add_right_comm ..)⟩
  obtain ⟨B,C,G,hB,hC,hG,hcash⟩ := hsde
  refine ⟨U,⟨hs,⟨h₁,h₂,fun s t hst => (hvec s t hst).1,fun s t hst => (hvec s t hst).2⟩,
    ⟨I,J,hI,hJ,?_⟩,?_,⟨B,C,?_,?_,?_⟩⟩,hu⟩
  · filter_upwards [hprice] with o ho t
    rw [ho t]
    simp only [logRow]
    ring
  · obtain ⟨K,hK,h₀⟩ := V5.brownian_zero_local_integral (d := H) (hT := D.pos) hc _ h₂
      (fun o => continuous_snd.comp (U o).continuous)
    refine ⟨G,K,?_,?_,?_⟩
    · simp only [Convention.row,fixedMomentFactor,Convention.r,mul_one]
      exact hG
    · simp only [Convention.row,fixedMomentFactor,Convention.r,one_pow,sub_self,sqrt_zero,mul_zero]
      exact hK
    filter_upwards [h₀,hcash] with o h0 he t
    rw [(he t).2,h0 t,add_zero,add_right_comm]
    rfl
  · convert hB using 2
    funext t z
    simp only [cashRow,cash,Convention.e,FactorFirstCoefficients.ofCalibrated,
      factorFirstPricePrefactor,factorFirstCorrelation,Prod.smul_fst,smul_eq_mul,Market.data]
    ring
  · convert hC using 2
    funext t z
    simp only [cashRow,cash,Convention.e,FactorFirstCoefficients.ofCalibrated,
      factorFirstPricePrefactor,factorFirstCorrelation,Prod.smul_snd,smul_eq_mul,Market.data]
    ring
  filter_upwards [hcash] with o he t
  simpa [cashRow,planarPathCoefficientIntegral,add_assoc] using (he t).1

end WeakSDE

end Limit

end Sequence

end
end LSV.Calibration.CIR
