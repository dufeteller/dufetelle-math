/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.FactorDrivers

/-!
# Rotating both price equations while retaining the factor Brownian motion
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval (Point Cylinder integral_version martingale_completed)
open ProbabilityTheory LSV.Interval.Clock
open LSV.Interval (cylinderPoint measurable_cylinderPoint pathHorizon)
open scoped ContDiff
variable {B : Bounds P D} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {Q : ℝ → ProbabilityMeasure ℝ} {S : Solution A B μ Q}


open OriginalLSVCoefficientValues
namespace FactorDrivers
variable
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {X Y W : Ω → Paths d.T}


set_option maxHeartbeats 4500000 in
theorem source (S : Solution A B μ Q) (ha : Autonomous d) :
    ∃ U, Source S U ∧ ∀ z t, (U z t).1 = S.sde.B z t := by
  let ℱ := natural d S.law
  let H := pathHorizon d.T
  have hc : relativeCompletedFiltration (S.law : Measure _) ℱ = ℱ :=
    relativeCompletedFiltration_idempotent _ _
  have hp := adapted_path_coefficient_progressive ℱ id S.sde.adapted
    (fun z => d.eta (z.1,0,z.2.2)) (d.meta'.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd)))
  have hi : H.IsContinuousLocalUnitClockItoIntegral d.T_pos.le (S.law : Measure _) ℱ
      (fun t z => S.sde.B z t) (H.progressiveRealExtension d.T_pos.le
        (fun t z => d.eta (t.val,0,(z t).2))) S.sde.factorIntegral := by
    apply integral_version S.sde.factorIto hc (H.progressiveRealExtension_measurable d.T_pos.le _ _ hp)
    filter_upwards [S.nonexit] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    let u := scalarTimeClamp d.T d.T_pos.le s
    change d.eta (s,z u) = d.eta (u.val,0,(z u).2)
    rw [show u.val = s from scalarTimeClamp_value _ _ _ ⟨hs.1.le,hs.2⟩]
    exact (ha _ ⟨hs.1.le,hs.2⟩ _ _ (hz u)).2.1
  let R := H.progressiveRealExtension d.T_pos.le
    (fun t (z : Paths d.T) => d.factorRho (t.val,z t))
  have hm : Martingale (fun t z => S.sde.W z t * S.sde.B z t -
      H.bracketDensityPrimitive R t z) ℱ (S.law : Measure _) := by
    apply martingale_completed S.sde.correlation hc
    · intro t
      have hw := (S.sde.priceBrownian.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl
      have hb := (S.sde.factorBrownian.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl
      have hr : Measurable (fun w : ℝ × Paths d.T => R w.1 w.2) :=
        H.progressiveRealExtension_measurable d.T_pos.le ℱ _
          (adapted_path_coefficient_progressive ℱ id S.sde.adapted _ d.factorRho_measurable)
      exact (hw.mul hb).sub hr.stronglyMeasurable.integral_prod_left'.measurable
    intro t
    filter_upwards [S.nonexit] with z hz
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    let u := scalarTimeClamp d.T d.T_pos.le s
    have ht : s ∈ Icc 0 d.T := ⟨hs.1.le,hs.2.trans t.2.2⟩
    change d.rho (s,z u) = d.rho (d.anchored (u.val,0,(z u).2))
    rw [d.anchored_eq (hz u),show u.val = s from scalarTimeClamp_value _ _ _ ht]
    exact (ha _ ht _ _ (hz u)).2.2
  have he : ∀ᵐ z ∂(S.law : Measure _), ∀ t : Icc (0:ℝ) d.T,
      (z t).1 = (z (origin d)).1 + S.sde.priceIntegral z t +
        planarPathCoefficientIntegral (fun w => -d.variance S.p w/2) d.T d.T_pos.le t.val z ∧
      (z t).2 = (z (origin d)).2 + S.sde.factorIntegral z t +
        planarPathCoefficientIntegral d.factorRow.drift d.T d.T_pos.le t.val z := by
    filter_upwards [S.sde.equations,S.nonexit] with z hz hn t
    constructor
    · rw [(hz t).1]
      simp only [planarPathCoefficientIntegral,integral_div,integral_neg]
      ring
    rw [(hz t).2,add_right_comm]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (ha _ ⟨hs.1.le,hs.2.trans t.2.2⟩ _ _ (hn (scalarTimeClamp _ _ s))).1

  let : Fact (0 ≤ H.T) := ⟨d.T_pos.le⟩
  let m := S.law.toMeasure
  let σ := fun w => √(d.variance S.p w)
  let r := fun (t : Icc (0:ℝ) d.T) (z : Paths d.T) => d.factorRho (t.val,z t)
  have hr := adapted_path_coefficient_progressive ℱ id S.sde.adapted _ d.factorRho_measurable
  have hg (t : Icc (0:ℝ) d.T) (z : Paths d.T) : |r t z| < 1 :=
    d.factorRho_bound _ t.2 _
  have hw := S.sde.priceBrownian
  have hb := S.sde.factorBrownian
  have hwc (z : Paths d.T) := (S.sde.W z).continuous
  have hbc (z : Paths d.T) := (S.sde.B z).continuous
  obtain ⟨V,_,hv,hbv,hwv,hpair⟩ := pointwise_rotation H d.T_pos m ℱ
    (fun t z => S.sde.W z t) (fun t z => S.sde.B z t) r hw hb hwc hbc hr hg hm hc
  let U := fun z => (S.sde.B z).prodMk (V z)
  have hvc (z : Paths d.T) := (V z).continuous
  have hs : Measurable σ :=
    ((d.measurable_effective S.equation.measurable).comp measurable_cylinderPoint).sqrt
  obtain ⟨J,K,hJ,hK,hJK⟩ := H.exists_factor_first_price_integrals d.T_pos m ℱ hc _ _ _
    (fun t z => σ (t.val,z t)) r hw hb hv hwc hbc hvc
    (adapted_path_coefficient_progressive ℱ id S.sde.adapted _ hs) hr
    (fun t z => (hg t z).le) hm hwv hbv S.sde.priceIntegral S.price_integral
  obtain ⟨I,hI,hcash⟩ := S.exponential_integral
  obtain ⟨F,G,hF,hG,hFG⟩ := H.exists_factor_first_price_integrals d.T_pos m ℱ hc _ _ _
    (fun t z => d.cash S.p (t.val,z t)) r hw hb hv hwc hbc hvc
    (adapted_path_coefficient_progressive ℱ id S.sde.adapted _ (d.cash_measurable S.equation.measurable))
    hr (fun t z => (hg t z).le) hm hwv hbv I hI
  refine ⟨U,⟨⟨hb,hv,fun s t hst => (hpair s t hst).1,fun s t hst => (hpair s t hst).2⟩,
    ⟨J,K,hJ,hK,?_⟩,⟨F,G,S.sde.factorIntegral,hF,hG,hi,?_⟩⟩,fun _ _ => rfl⟩
  · filter_upwards [he,hJK] with z hz hj t
    exact (hz t).1.trans (by erw [hj t]; rfl)
  filter_upwards [he,hcash,hFG] with z hz hw' hf t
  constructor
  · exact (hw' t).trans (by rw [hf t,add_assoc])
  exact (hz t).2.trans (add_right_comm ..)

end FactorDrivers


end
end LSV.Calibration.V5
