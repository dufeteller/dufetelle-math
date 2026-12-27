/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveM1
import LSV.Classical.Compatibility

/-! The scalar periodic price input depends on the price data alone.
In particular, changing the positive-factor clamp does not change it. -/

open MeasureTheory ProbabilityTheory

set_option autoImplicit false

namespace LSV

theorem SmoothPeriodicScalarInput.eq_of_data (d e : SmoothPeriodicScalarInput)
    (hT : d.T = e.T) (hL : d.L = e.L) (ha : d.a = e.a) (hr : d.r = e.r) : d = e := by
  cases d
  cases e
  cases hT
  cases hL
  cases ha
  cases hr
  rfl

theorem OriginalLSVCoefficientValues.scalarWeakInput_eq_of_price_data
    (d e : OriginalLSVCoefficientValues) (hd : 0 < d.T) (he : 0 < e.T)
    (hT : d.T = e.T) (hmin : d.amin = e.amin) (ha : d.a = e.a)
    (μ ν : ProbabilityMeasure (ℝ × ℝ)) (hμ : μ.map Prod.fst = ν.map Prod.fst)
    (n : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    d.scalarWeakInput hd n lam hlam μ = e.scalarWeakInput he n lam hlam ν := by
  refine SmoothPeriodicScalarInput.eq_of_data (d.scalarWeakInput hd n lam hlam μ)
    (e.scalarWeakInput he n lam hlam ν) hT rfl ?_ ?_
  · rw [(d.scalarWeakInput_identification hd n lam hlam μ).1,
      (e.scalarWeakInput_identification he n lam hlam ν).1,hT,hmin,ha]
  · rw [(d.scalarWeakInput_identification hd n lam hlam μ).2,
      (e.scalarWeakInput_identification he n lam hlam ν).2]
    funext x
    let L := 2*driftTorusRadius n
    let v := initialGaussianVariance n lam
    let f := fun y : ℝ => periodicGaussian L v (x-y-L/2)
    have hf : Continuous f := (periodicGaussian_smooth L v
      (mul_pos (by norm_num) (driftTorusRadius_pos n)) (initialGaussianVariance_positive n lam hlam)).continuous.comp
        ((continuous_const.sub continuous_id).sub continuous_const)
    have hm := congrArg (fun Q : ProbabilityMeasure ℝ => ∫ y,f y ∂(Q : Measure ℝ)) hμ
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      integral_map_of_stronglyMeasurable measurable_fst hf.stronglyMeasurable,
      integral_map_of_stronglyMeasurable measurable_fst hf.stronglyMeasurable] at hm
    exact hm

namespace PositiveFactor.Scaffold

open LSV.Heston LSV.HestonPreparation

variable {A : LocalVariance} {P : PositiveParameters}

/-- The inner classical price densities coincide at each inner index
across the entire positive approximation, including for dependent initial coordinates. -/
theorem PositiveInput.periodicScalarPriceDensity_common
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (n k : ℕ) :
    ((F.coefficients n).scalarClassicalDensity A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)).jet 0 =
      ((F.coefficients 0).scalarClassicalDensity A.T_pos k 1 (by norm_num) (clippedInitialLaw μ 0)).jet 0 := by
  let J := initial_log_approximation μ I.factor_pos
  have hμ : (clippedInitialLaw μ n).map Prod.fst = (clippedInitialLaw μ 0).map Prod.fst := by
    rw [← J.actual n, ← J.actual 0, J.price n,J.price 0]
  have hEq := (F.coefficients n).scalarWeakInput_eq_of_price_data (F.coefficients 0)
    A.T_pos A.T_pos rfl rfl rfl _ _ hμ k 1 (by norm_num)
  exact congrArg (fun d : SmoothPeriodicScalarInput => d.classicalDensity.jet 0) hEq

end PositiveFactor.Scaffold
end LSV
