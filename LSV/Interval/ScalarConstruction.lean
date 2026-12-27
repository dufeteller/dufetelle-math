/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ScalarData
import LSV.Interval.ScalarDensity
import LSV.Interval.PathSystems
import LSV.ScalarCalibratedPriceExpectation

/-!
# Scalar construction and existence at all finite ranks from the model data

The scalar process, its positive continuous density and its price
expectation are derived from (H) on the same path law. The scalar SDE
uses the original coefficient. A Lipschitz representative is used only
inside the transition-kernel estimates.
-/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

theorem priceDensity_of_kernel {T : ℝ} {a : ℝ × ℝ → ℝ} {Q : ℝ → ProbabilityMeasure ℝ}
    (hk : HasPositiveGaussianScalarKernel a T) (hm : HasPositiveGaussianMixtureCurve Q a T) :
    Nonempty (PriceDensity T Q) := by
  obtain ⟨_,hc,_,_,_,_,B,V,_,_,hB,hV,hbound,_⟩ := hk
  obtain ⟨C,hC,h⟩ := kernel_mixture_regular _ hV hB hbound
    (fun t ht => hc 0 t le_rfl ht.1 ht.2) (Q 0)
  exact ⟨⟨scalarParametrixInitialMixture a (Q 0),hm.1,fun t ht => (hm.2.2.1 t ht).2.2.2,
    fun t ht => (hm.2.2.1 t ht).1,fun t ht => (hm.2.2.1 t ht).2.2.1,hm.2.1,
    fun t ht => (h t ht).1,⟨C,hC,fun t ht => (h t ht).2⟩⟩⟩

variable {d : Model} {P : Potential d} {D : Directions d}

structure ScalarRealization (H : Target d) (μ : ProbabilityMeasure (ℝ × ℝ)) where
  ν : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)
  W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ
  brownian : FiniteHorizonBrownian d.T d.T_pos.le (ν : Measure _)
    (scalarNaturalPathFiltration d.T) W
  ito : H.scalarData.IsScalarItoSolution d.T_pos.le (ν : Measure _)
    (scalarNaturalPathFiltration d.T) W id
  initial : scalarPathMarginal d.T d.T_pos.le ν 0 = μ.map Prod.fst
  equation : HasScalarScoreDensityCurve (scalarPathMarginal d.T d.T_pos.le ν) d.a d.T
  density : PriceDensity d.T (scalarPathMarginal d.T d.T_pos.le ν)
  price : ∀ t ∈ Icc 0 d.T,
    Integrable exp (scalarPathMarginal d.T d.T_pos.le ν t : Measure ℝ) ∧
    (∫ x, exp x ∂(scalarPathMarginal d.T d.T_pos.le ν t : Measure ℝ)) =
      (∫ x, exp x ∂(scalarPathMarginal d.T d.T_pos.le ν 0 : Measure ℝ))

theorem Target.realization (H : Target d) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hi : Integrable exp (μ.map Prod.fst : Measure ℝ)) :
    Nonempty (ScalarRealization H μ) := by
  obtain ⟨ν,_,_,_,h₀,hQ,_,_,_,rep,hk,hm,W,hw,_,_,_,hs⟩ :=
    H.scalarData.scalarEuler_exists_positive_gaussian_density d.T_pos 0 le_rfl μ
      H.ax H.axx (max H.K 0) (le_max_right _ _) H.mx H.mxx H.joint_derivatives H.weak H.continuous
  obtain ⟨q⟩ := priceDensity_of_kernel hk hm
  have hp := scalar_gaussian_price_expectation _ d.a rep.coefficient d.T H.amax
    d.T_pos.le d.ma (H.amin_pos.le.trans H.ordered) H.abs_le hQ hm (by rw [h₀]; exact hi)
  exact ⟨⟨ν,W,hw,hs,h₀,hQ,q,hp⟩⟩

abbrev ScalarRealization.Q {H : Target d} {μ : ProbabilityMeasure (ℝ × ℝ)}
    (Z : ScalarRealization H μ) := scalarPathMarginal d.T d.T_pos.le Z.ν

/-- Only the original coefficient data and the joint initial law are
inputs. The single scalar realization precedes all choices of ranks,
test functions, penalties, tolerances and potential weights. -/
theorem calibrated_finite_existence (H : Target d) (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    ∃ Z : ScalarRealization H μ, AllFiniteSystems P μ Z.Q := by
  obtain ⟨Z⟩ := H.realization μ hμ.scalar_exp
  exact ⟨Z,path_finite_systems B H μ hμ Z.ν Z.initial⟩

end
end LSV.Interval
