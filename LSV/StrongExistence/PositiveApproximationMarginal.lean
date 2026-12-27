/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveWeakDerivatives
import LSV.PositiveFactor.Scaffold.SelectedScalarMarginal
import LSV.StrongExistence.CanonicalPriceMarginal
import LSV.StrongExistence.GaussianMarginalStrips

/-! The exact common scalar marginal gives the uniform price lower
bound in Lemma 15.3 for all outer positive-factor approximations. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.PositiveFactor.Scaffold

open LSV.Heston LSV.HestonPreparation
open OriginalLSVCoefficientValues.WholeSpaceDensityCurve

/-- All the exterior positive-factor approximations have one scalar
Gaussian mixture. The density obtained by integrating the actual joint
density in the factor coordinate inherits the lower bound on every
positive-time compact strip, simultaneously for every index. -/
theorem PositiveInput.selected_price_marginals_local_bounds
    {A : LocalVariance} {P : PositiveParameters}
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (δ R : ℝ) (hδ : 0 < δ) (hR : 0 < R) :
    let G := F.selected μ I F.sourceDerivatives
    ∃ c b : ℝ≥0∞, 0 < c ∧ b ≠ ⊤ ∧
      ∀ᵐ t ∂volume.restrict (Ioc δ A.T), ∀ᵐ x ∂volume.restrict (Icc (-R) R),
        ∀ n : ℕ, c ≤ (G n).curve.priceMarginalDensity (t,x) ∧ (G n).curve.priceMarginalDensity (t,x) ≤ b := by
  intro G
  obtain ⟨Q,_,_,_,hscore,hcal,_⟩ := F.selected_common_scalar_marginal μ I F.sourceDerivatives
  let d := F.coefficients 0
  let q := scalarPathMarginal A.T A.T_pos.le Q
  obtain ⟨L,rep,hmix⟩ := d.gaussian_mixture_of_score_curve q hscore A.D A.DD A.K A.K_nonneg
      A.measurable_D A.measurable_DD A.derivative_bounds A.weak A.continuous_a
  apply hmix.bounds_for_common_densities A.T_pos (fun n => (G n).curve.priceMarginalDensity)
    (fun n => priceMarginalDensity_measurable (S := (G n).curve)) _ δ R hδ hR
  intro n
  filter_upwards [priceMarginalDensity_represents_price (S := (G n).curve),
    ae_restrict_mem (measurableSet_Ioc (a := 0) (b := A.T))] with t ht ht'
  let s : Icc (0 : ℝ) A.T := ⟨t, ht'.1.le, ht'.2⟩
  have he := congrArg (fun m : ProbabilityMeasure ℝ => (m : Measure ℝ)) (hcal n s)
  rw [ProbabilityMeasure.toMeasure_map] at he
  exact ht.symm.trans he

end LSV.PositiveFactor.Scaffold
