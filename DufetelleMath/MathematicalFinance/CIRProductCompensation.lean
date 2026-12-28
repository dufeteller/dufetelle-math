/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! The exact compensating vertical flux of the stationary CIR product. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace DufetelleMath.MathematicalFinance

private theorem gammaPowerSucc {y shape : ℝ} (hy : 0 < y) :
    y^shape = y^(shape-1)*y := by
  calc
    y^shape = y^(shape-1+1) := by rw [sub_add_cancel]
    _ = _ := by rw [Real.rpow_add hy, Real.rpow_one]

/-- Differentiating `y π(y)` produces the centered variance multiplier of
  the stationary gamma density. -/
theorem hasDerivAt_mul_cirGammaPDF {shape rate y : ℝ}
    (hshape : 0 < shape) (hrate : 0 < rate) (hy : 0 < y) :
    HasDerivAt (fun z => z*gammaPDFReal shape rate z)
      (shape*(1-y/(shape/rate))*gammaPDFReal shape rate y) y := by
  let c := rate^shape / Real.Gamma shape
  let F := fun z : ℝ => c*(z^shape*Real.exp (-(rate*z)))
  have hPow := Real.hasDerivAt_rpow_const (x := y) (p := shape) (Or.inl hy.ne')
  have hArg : HasDerivAt (fun z : ℝ => -(rate*z)) (-rate) y := by
    have hd : HasDerivAt (fun z : ℝ => rate*z) rate y := by
      simpa only [mul_one,id_eq] using (hasDerivAt_id y).const_mul rate
    have he := hd.const_mul (-1)
    simpa only [neg_one_mul] using he
  have h := (hPow.mul hArg.exp).const_mul c
  have he : c*(shape*y^(shape-1)*Real.exp (-(rate*y)) +
      y^shape*(Real.exp (-(rate*y)) * -rate)) =
      shape*(1-y/(shape/rate))*gammaPDFReal shape rate y := by
    rw [gammaPDFReal,ite_eq_left hy.le, gammaPowerSucc (shape := shape) hy]
    dsimp only [c]
    field_simp
    ring
  have hF : HasDerivAt F (shape*(1-y/(shape/rate))*gammaPDFReal shape rate y) y := by
    convert h using 1
    exact he.symm
  apply hF.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with z hz
  change 0 < z at hz
  simp only [F,c,gammaPDFReal,ite_eq_left hz.le]
  rw [gammaPowerSucc (shape := shape) hz]
  ring

/-- The compensating primitive of the stationary gamma product is exactly
  `y π(y) / shape`. The formula holds up to the natural left endpoint. -/
theorem integral_cirGammaPDF_compensation {shape rate y : ℝ}
    (hshape : 1 < shape) (hrate : 0 < rate) (hy : 0 ≤ y) :
    (∫ z in (0:ℝ)..y, (1-z/(shape/rate))*gammaPDFReal shape rate z) =
      y*gammaPDFReal shape rate y/shape := by
  have hshape₀ : 0 < shape := by linarith
  let c := rate^shape / Real.Gamma shape
  let F := fun z : ℝ => z*gammaPDFReal shape rate z/shape
  let P := fun z : ℝ => c*(z^shape*Real.exp (-(rate*z)))/shape
  have hPDF : EqOn (gammaPDFReal shape rate)
      (fun z => c*(z^(shape-1)*Real.exp (-(rate*z)))) (Ici 0) := by
    intro z hz
    rw [gammaPDFReal,ite_eq_left (show 0 ≤ z from hz)]
    simp only [c,mul_assoc]
  have hF : EqOn F P (Icc 0 y) := by
    intro z hz
    rcases hz.1.eq_or_lt with he | hp
    · subst z
      simp [F,P,Real.zero_rpow hshape₀.ne']
    · have hp' : 0 < z := hp
      simp only [F,P,hPDF (show z ∈ Ici (0:ℝ) from hp'.le)]
      rw [gammaPowerSucc (shape := shape) hp']
      ring
  have hP : Continuous P := by
    have h1 : Continuous (fun z : ℝ => z ^ shape) := continuous_id.rpow_const (fun _ => Or.inr hshape₀.le)
    have h2 : Continuous (fun z : ℝ => Real.exp (-(rate*z))) := by fun_prop
    exact ((h1.mul h2).const_mul c).div_const shape
  have hContinuous : ContinuousOn F (Icc 0 y) := hP.continuousOn.congr hF
  have hint : IntervalIntegrable (fun z : ℝ => (1-z/(shape/rate))*gammaPDFReal shape rate z)
      volume 0 y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hy]
    have h1 : Continuous (fun z : ℝ => z ^ (shape-1)) :=
      continuous_id.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hshape.le))
    have h2 : Continuous (fun z : ℝ => Real.exp (-(rate*z))) := by fun_prop
    refine ContinuousOn.mul (by fun_prop) (((h1.mul h2).const_mul c).continuousOn.congr ?_)
    intro z hz
    exact hPDF hz.1
  have hD (z : ℝ) (hz : z ∈ Ioo 0 y) :
      HasDerivAt F ((1-z/(shape/rate))*gammaPDFReal shape rate z) z := by
    convert (hasDerivAt_mul_cirGammaPDF hshape₀ hrate hz.1).div_const shape using 1
    field_simp
  simpa only [F,zero_mul,zero_div,sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy hContinuous hD hint

/-- At the stationary CIR parameters, the derivative of the covariance
weighted density equals twice the drift weighted density. -/
theorem hasDerivAt_cirStationaryFibreFlux {κ θ ξ y : ℝ}
    (hκ : 0 < κ) (hθ : 0 < θ) (hξ : 0 < ξ) (hy : 0 < y) :
    let ν := 2*κ*θ/ξ^2
    let rate := 2*κ/ξ^2
    HasDerivAt (fun z => ξ^2*z*gammaPDFReal ν rate z)
      (2*κ*(θ-y)*gammaPDFReal ν rate y) y := by
  intro ν rate
  have hν : 0 < ν := by dsimp only [ν]; positivity
  have hrate : 0 < rate := by dsimp only [rate]; positivity
  have hMean : ν/rate = θ := by dsimp only [ν,rate]; field_simp
  have hFlux : ξ^2*ν*(1-y/(ν/rate)) = 2*κ*(θ-y) := by
    rw [hMean]
    dsimp only [ν]
    field_simp
  have h := (hasDerivAt_mul_cirGammaPDF hν hrate hy).const_mul (ξ^2)
  convert h using 1
  · funext z
    ring
  · rw [← mul_assoc,← mul_assoc,hFlux]

/-- The compensating crossed covariance produces exactly the missing
price transport on a product reference. Each derivative is evaluated
on the physical one-dimensional coordinate before recombining the terms. -/
theorem compensatedProductReference_fluxBalance {q : ℝ → ℝ → ℝ}
    {priceCurrent π m H : ℝ → ℝ} {t x y : ℝ}
    (hPrice : HasDerivAt priceCurrent (deriv priceCurrent x) x)
    (hTime : HasDerivAt (fun s => q s x) (deriv priceCurrent x) t)
    (hVertical : HasDerivAt (fun z => H z*π z) ((1-m y)*π y) y) :
    deriv (fun s => q s x*π y) t =
      deriv (fun u => priceCurrent u*(m y*π y)) x +
        deriv (fun u => deriv (fun z => priceCurrent u*(H z*π z)) y) x := by
  rw [(hTime.mul_const (π y)).deriv, (hPrice.mul_const (m y*π y)).deriv]
  simp_rw [fun u => (hVertical.const_mul (priceCurrent u)).deriv]
  rw [(hPrice.mul_const ((1-m y)*π y)).deriv]
  ring

/-- At the gamma product reference, the compensating correlation is
independent of the interior factor value. -/
theorem cirCompensatingCorrelation_eq {ν ξ θ y a D : ℝ}
    (hν : 0 < ν) (hξ : 0 < ξ) (hθ : 0 < θ) (hy : 0 < y) (ha : 0 < a) :
    D*(y/ν)/((ξ*Real.sqrt y)*Real.sqrt (a*(y/θ))) =
      D*Real.sqrt θ/(ν*ξ*Real.sqrt a) := by
  rw [Real.sqrt_mul ha.le,Real.sqrt_div hy.le]
  field_simp [Real.sqrt_ne_zero'.mpr hθ,Real.sqrt_ne_zero'.mpr hy,Real.sqrt_ne_zero'.mpr ha]
  simp only [Real.sq_sqrt hy.le]

/-- The compensating product flux tends to zero at the right boundary. -/
theorem tendsto_cirGammaPDF_compensation_atTop {shape rate : ℝ} (hrate : 0 < rate) :
    Tendsto (fun y => y*gammaPDFReal shape rate y/shape) atTop (𝓝 0) := by
  let c := rate^shape / Real.Gamma shape
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero shape rate hrate).const_mul c
  have hd : Tendsto (fun y : ℝ => c*(y^shape*Real.exp (-(rate*y)))/shape) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div,neg_mul] using h.div_const shape
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [gammaPDFReal,ite_eq_left hy.le,gammaPowerSucc (shape := shape) hy]
  dsimp only [c]
  ring

end DufetelleMath.MathematicalFinance
