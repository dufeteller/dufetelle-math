/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarEulerPositiveGaussianDensity
import LSV.StrongExistence.ScalarForwardUniqueness

/-! The prescribed scalar marginal of an arbitrary calibrated law. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.OriginalLSVCoefficientValues

/-- Under (H1), a scalar forward curve with local variance `a` and drift
`-a/2` has the reference scalar density for the same initial law. It is
bounded on every positive-time strip, with no initial moment assumption. -/
theorem specified_scalar_price_density
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (Q : ℝ → ProbabilityMeasure ℝ) (hQ : Continuous Q)
    (hEQ : HasScalarWeakEquationWithDrift Q d.a (fun z => -d.a z / 2) d.T)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (hinit : Q 0 = μ₀.map Prod.fst)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 d.T}, |D z| + |DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T), Continuous (fun x => d.a (t,x))) :
    ∃ q : ℝ × ℝ → ℝ≥0∞, Measurable q ∧
      (∀ t ∈ Ioc 0 d.T, (Q t : Measure ℝ) = volume.withDensity (fun x => q (t,x))) ∧
      ∀ δ : ℝ, 0 < δ → ∃ b : ℝ≥0∞, b ≠ ∞ ∧
        ∀ᵐ t ∂volume.restrict (Ioc δ d.T), ∀ᵐ x ∂volume, q (t,x) ≤ b := by
  obtain ⟨P,_,_,_,hP₀,hP,_,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    d.scalarEuler_exists_positive_gaussian_density hT 0 le_rfl μ₀ D DD K hK hD hDD hb hsec hc
  let R := scalarPathMarginal d.T hT.le P
  obtain ⟨hRc,f,hfm,hf₀,C,hC,hSlice,hER⟩ := hP
  have he : HasScalarWeakEquationWithDrift R d.a (fun z => -d.a z / 2) d.T := by
    intro g hg hgK t ht
    have hp (s x : ℝ) : d.a (s,x)/2 * (deriv (deriv g) x - deriv g x) =
        d.a (s,x)/2 * deriv (deriv g) x + (-d.a (s,x)/2) * deriv g x := by ring
    simpa only [R,hp] using hER g hg hgK t ht
  have hab (t : ℝ) (ht : t ∈ Icc 0 d.T) (x : ℝ) :
      d.a (t,x) ∈ Icc d.amin d.amax ∧ |-(d.a (t,x)) / 2| ≤ d.amax / 2 := by
    have ha := d.a_bounds t ht x
    refine ⟨ha,?_⟩
    rw [abs_div,abs_neg,abs_of_nonneg (d.amin_pos.le.trans ha.1),abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [ha.2]
  have hQR := scalar_fokkerPlanck_with_drift_probability_curve_unique Q R hQ hRc d.a
    (fun z => -d.a z / 2) d.a_measurable (d.a_measurable.neg.div measurable_const)
    hT d.amin_pos hab hEQ he (hinit.trans hP₀.symm)
  refine ⟨fun z => ENNReal.ofReal (f z),hfm.ennreal_ofReal,?_,?_⟩
  · intro t ht
    rw [hQR t ⟨ht.1.le,ht.2⟩]
    exact (hSlice t ht).1.symm
  · intro δ hδ
    let B := 1 + C * (1 + (1/δ)^((1 : ℝ)/2))
    refine ⟨ENNReal.ofReal B,ENNReal.ofReal_ne_top,?_⟩
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc δ d.T))] with t ht
    have ht₀ := hδ.trans ht.1
    filter_upwards [(hSlice t ⟨ht₀,ht.2⟩).2.2.2] with x hx
    apply ENNReal.ofReal_le_ofReal (hx.trans ?_)
    dsimp [B]
    have hdiv := one_div_le_one_div_of_le hδ ht.1.le
    gcongr

end LSV.OriginalLSVCoefficientValues
