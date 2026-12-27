/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.JointSections
import LSV.Interval.ZeroDensity

/-!
# From one-dimensional sections to global weak spatial derivatives

Integration against a smooth compact test on the entire plane uses
the ordinary scalar section in price. For factor sections the test
need not vanish at an endpoint. This is exactly where the decay of
the conditional law enters the zero extension.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → InteriorTest d} {L : ℝ} {H : Target d} {p : Cylinder → ℝ} {t : ℝ}

theorem Model.extended_slice (hi : Integrable (Model.slice p t) d.plane) :
    Integrable (fun z => d.extended p (t,z)) volume ∧
    (∫ z, |d.extended p (t,z)|) = ∫ z, |Model.slice p t z| ∂d.plane := by
  rw [d.plane_eq] at hi ⊢
  refine ⟨(integrable_indicator_iff d.band_measurable).mpr hi,?_⟩
  rw [← integral_indicator d.band_measurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases h : z ∈ d.band <;> simp [Model.extended,h]

theorem integrable_test {m : Measure (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hi : Integrable f m) (g : smoothCompactTests) :
    Integrable (fun z => f z * g z) m := by
  obtain ⟨C,hC⟩ := g.property.2.exists_bound_of_continuous g.property.1.continuous
  exact hi.mul_bdd g.property.1.continuous.aestronglyMeasurable (ae_of_all _ hC)

theorem SectionDerivative.test_x {f F : ℝ → ℝ} (h : SectionDerivative univ f F)
    (g : smoothCompactTests) (y : ℝ) :
    (∫ x, F x * g (x,y)) = -(∫ x, f x * testDx g (x,y)) := by
  let ψ := fun x => g (x,y)
  have hc : ContDiff ℝ ∞ ψ := g.property.1.comp (contDiff_id.prodMk contDiff_const)
  have hk : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (IsCompact.image g.property.2 continuous_fst)
    exact fun x hx => ⟨(x,y),subset_tsupport _ hx,rfl⟩
  have he : deriv ψ = fun x => testDx g (x,y) :=
    funext fun x => (testDx_spec g x y).deriv
  have hh := ((sectionDerivative_univ_iff _ _).mp h).2.2 ψ hc hk
  rw [he] at hh
  exact hh

namespace Approximation
variable (Z : ScalarRealization H μ) (S : Approximation P μ Z.Q φ L)
  (n : ℕ) (ht : t ∈ Icc (S.W n).τ d.T)

include ht in
theorem weak_price
    (hi : Integrable (Model.slice (fun z => S.density Z.density n z * S.X Z.density n z) t)
      d.plane) (g : smoothCompactTests) :
    (∫ z, d.extended (fun w => S.density Z.density n w * S.X Z.density n w) (t,z) * g z) =
      -(∫ z, d.extended (S.density Z.density n) (t,z) * testDx g z) := by
  have hp : Integrable (Model.slice (S.density Z.density n) t) d.plane :=
    ((S.W n).joint_slice Z.density (S.θ n) (S.continuous n) ht).1
  rw [d.extended_average,d.extended_average,integral_prod_symm _ (integrable_test hi g),
    integral_prod_symm _ (integrable_test hp (testDx g)),← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun y => (S.price_section Z n ht y).test_x g y)

include ht in
theorem weak_factor
    (hi : Integrable (Model.slice (fun z => S.density Z.density n z * S.Y n z) t)
      d.plane) (g : smoothCompactTests) :
    (∫ z, d.extended (fun w => S.density Z.density n w * S.Y n w) (t,z) * g z) =
      -(∫ z, d.extended (S.density Z.density n) (t,z) * testDy g z) := by
  have hp : Integrable (Model.slice (S.density Z.density n) t) d.plane :=
    ((S.W n).joint_slice Z.density (S.θ n) (S.continuous n) ht).1
  rw [d.extended_average,d.extended_average,integral_prod _ (integrable_test hi g),
    integral_prod _ (integrable_test hp (testDy g)),← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x => S.factor_section Z n ht x g)

end Approximation
end
end LSV.Interval
