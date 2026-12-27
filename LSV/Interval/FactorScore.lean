/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FibreIntegration
import LSV.Interval.SpatialDerivatives

/-!
# Factor derivatives for the actual exponential family

The factor logarithmic derivative is explicit because normalization
does not depend on the factor variable. The two derivatives of the
potential suffice. No spatial derivative of the factor drift occurs.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]

theorem Model.section_C1 (d : Model) {u v : ℝ → ℝ}
    (hd : ∀ y ∈ d.I, HasDerivAt u (v y) y) (hc : ContinuousOn v d.I) :
    SectionDerivative d.I u v := by
  have hh : ContDiffOn ℝ 1 u d.I := by
    refine (contDiffOn_one_iff_derivWithin (d.isOpen.uniqueDiffOn)).mpr
      ⟨fun y hy => (hd y hy).differentiableAt.differentiableWithinAt,?_⟩
    exact hc.congr fun y hy => (hd y hy).hasDerivWithinAt.derivWithin
      (d.isOpen.uniqueDiffOn y hy)
  exact ⟨u,Filter.EventuallyEq.rfl,fun _ ha _ hb =>
    (hh.mono (d.interval.uIcc_subset ha hb)).absolutelyContinuousOnInterval,
    d.ae_factor.mono hd⟩

def testDy (f : smoothCompactTests) : smoothCompactTests :=
  ⟨smoothTestDerivative (0,1) f,(f.property.1.fderiv_right (by simp)).clm_apply contDiff_const,
    f.property.2.fderiv_apply ℝ (0,1)⟩

theorem testDy_spec (f : smoothCompactTests) (x y : ℝ) :
    HasDerivAt (fun v => f (x,v)) (testDy f (x,y)) y := by
  have hh := (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact (f.property.1.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y hh

theorem testDy_potential (φ : ι → InteriorTest d) (v : ι → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    testDy (potentialTest φ v s) z = potentialTest (fun i => (φ i).dy) v s z := by
  have he := testDy_spec (potentialTest φ v s) z.1 z.2
  simp_rw [potentialTest_apply] at he
  have hh := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (testDy_spec (φ i).φ z.1 z.2).const_mul (v i))
  rw [potentialTest_apply]
  exact he.unique (hh.div_const s)

theorem Potential.Slow.test (P : Potential d) {t : ℝ} (ht : t ∈ Icc 0 d.T)
    (f : smoothCompactTests) (x : ℝ) : P.Slow t (fun y => f (x,y)) := by
  obtain ⟨K,hK⟩ := f.property.2.exists_bound_of_continuous f.property.1.continuous
  exact bounded P ht (f.property.1.continuous.measurable.comp
    (measurable_const.prodMk measurable_id)) (C := K) (ae_of_all _ fun y => hK (x,y))

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ) (x : ℝ)

def factorScore (y : ℝ) :=
  testDy (potentialTest φ v A.scale) (x,y) - A.L / A.scale * P.Uy (A.t,y)

def factorSlope (y : ℝ) :=
  testDy (testDy (potentialTest φ v A.scale)) (x,y) - A.L / A.scale * P.Uyy (A.t,y)

theorem factorScore_slow : P.Slow A.t (A.factorScore φ v x) :=
  (Potential.Slow.test P A.ht _ x).sub ((Potential.Slow.Uy P A.ht).const_mul A.ht _)

theorem factorSlope_slow : P.Slow A.t (A.factorSlope φ v x) :=
  (Potential.Slow.test P A.ht _ x).sub ((Potential.Slow.Uyy P A.ht).const_mul A.ht _)

theorem factorScore_deriv (y : ℝ) (hy : y ∈ d.I) :
    HasDerivAt (A.factorScore φ v x) (A.factorSlope φ v x y) y :=
  (testDy_spec (testDy (potentialTest φ v A.scale)) x y).sub
    ((P.dyy A.t A.ht y hy).const_mul _)

theorem factorScore_section :
    SectionDerivative d.I (A.factorScore φ v x) (A.factorSlope φ v x) := by
  apply d.section_C1 (A.factorScore_deriv φ v x)
  exact (((testDy (testDy (potentialTest φ v A.scale))).property.1.continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn).sub
    (continuousOn_const.mul ((P.continuous P.Uyy (by simp)).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨A.ht,hy⟩)))

include hφ in
theorem factor_exponent_deriv (y : ℝ) (hy : y ∈ d.I) :
    HasDerivAt (A.fibre v x).exponent (A.factorScore φ v x y) y := by
  have he : (A.fibre v x).z = fun w => potentialTest φ v A.scale (x,w) := by
    funext w
    simp only [fibre,z,hφ,potentialTest_apply,InteriorTest.bounded_apply]
  unfold Fibre.exponent
  rw [he]
  exact (testDy_spec (potentialTest φ v A.scale) x y).sub ((P.dy A.t A.ht y hy).const_mul _)

include hφ in
theorem factor_density_deriv (y : ℝ) (hy : y ∈ d.I) :
    HasDerivAt (A.fibre v x).u ((A.fibre v x).u y * A.factorScore φ v x y) y := by
  rw [Fibre.u,div_mul_eq_mul_div]
  exact (A.factor_exponent_deriv φ hφ v x y hy).exp.div_const _

include hφ in
theorem factor_density_section :
    SectionDerivative d.I (A.fibre v x).u
      (fun y => (A.fibre v x).u y * A.factorScore φ v x y) :=
  d.section_C1 (A.factor_density_deriv φ hφ v x)
    ((show ContinuousOn (A.fibre v x).u d.I from fun y hy =>
      (A.factor_density_deriv φ hφ v x y hy).continuousAt.continuousWithinAt).mul
      (show ContinuousOn (A.factorScore φ v x) d.I from fun y hy =>
        (A.factorScore_deriv φ v x y hy).continuousAt.continuousWithinAt))

include hφ in
theorem entropy_estimate :
    (A.fibre v x).entropy ≤ ∫ y, |A.factorScore φ v x y| ∂(A.fibre v x).law :=
  (A.fibre v x).entropy_upper (A.factor_density_section φ hφ v x) (A.factorScore_slow φ v x)

end Family
end
end LSV.Interval
