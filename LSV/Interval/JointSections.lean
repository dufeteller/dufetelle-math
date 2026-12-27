/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.JointScores

/-!
# Weak derivatives of the finite densities on spatial lines

In price we differentiate the logarithm of the ordinary conditional
density, whose only nonconstant normalization term is a smooth
compact perturbation. In the factor direction the zero boundary
term is already included in the integration by parts on the fibre.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → InteriorTest d} {L : ℝ} {H : Target d}

namespace Family
variable (A : Family P ι) (ψ : ι → InteriorTest d) (hψ : A.test = fun i => (ψ i).bounded)
  (v : ι → ℝ)

include hψ in
theorem log_price_formula (x y : ℝ) :
    log ((A.fibre v x).u y) = potentialTest ψ v A.scale (x,y) -
      A.L / A.scale * P.U (A.t,y) - (A.deviation v x + A.psi 0 0) / A.scale := by
  rw [Fibre.log_u,deviation,sub_add_cancel]
  have he : potentialTest ψ v A.scale (x,y) = A.z v x y := by
    simp only [potentialTest_apply,z,hψ,InteriorTest.bounded_apply]
  rw [he,psi,mul_div_cancel_left₀ _ A.scale_pos.ne']
  rfl

include hψ in
theorem price_density_section (y : ℝ) :
    SectionDerivative univ (fun x => (A.fibre v x).u y)
      (fun x => (A.fibre v x).u y * A.centeredDx ψ v x y) := by
  have hc := (A.spatial_test ψ hψ v).1
  apply SectionDerivative.exp_of_log _ (fun x => (A.fibre v x).u_pos y)
  apply SectionDerivative.smooth_line
  · simp_rw [A.log_price_formula ψ hψ]
    exact (((potentialTest ψ v A.scale).property.1.comp
      (contDiff_id.prodMk contDiff_const)).sub contDiff_const |>.sub
        ((hc.add contDiff_const).div_const _)).of_le (by simp)
  intro x
  have hd := (hc.differentiable (by simp) x).hasDerivAt
  rw [A.spatial_dx ψ hψ v x] at hd
  have hh := (hd.add_const (A.psi 0 0)).div_const A.scale
  rw [mul_div_cancel_left₀ _ A.scale_pos.ne'] at hh
  simp_rw [A.log_price_formula ψ hψ]
  exact ((testDx_spec _ x y).sub_const _).sub hh

include hψ in
theorem factor_test (x : ℝ) (g : smoothCompactTests) :
    (∫ y, (A.fibre v x).u y * A.factorScore ψ v x y * g (x,y) ∂d.factor) =
      -(∫ y, (A.fibre v x).u y * testDy g (x,y) ∂d.factor) := by
  let m := A.fibre v x
  have he := m.parts (A.factor_density_section ψ hψ v x) (A.factorScore_slow ψ v x)
    (Potential.Slow.test P A.ht g x) (Potential.Slow.test P A.ht (testDy g) x)
    (d.section_C1 (fun y _ => testDy_spec g x y)
      ((testDy g).property.1.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
  rw [m.average,m.average] at he
  simp only [mul_assoc]
  exact (neg_eq_iff_eq_neg.mp he.symm)

end Family

namespace Approximation
variable (Z : ScalarRealization H μ) (S : Approximation P μ Z.Q φ L)
  (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T)

include ht in
theorem price_section (y : ℝ) :
    SectionDerivative univ (fun x => S.density Z.density n ((t,x),y))
      (fun x => S.density Z.density n ((t,x),y) * S.X Z.density n ((t,x),y)) := by
  let W := S.W n
  let A := W.family t
  let v := S.θ n t
  let q := Z.density
  have hq : SectionDerivative univ (fun x => q.q (t,x)) (fun x => q.q (t,x)*q.score (t,x)) := by
    simp only [SectionDerivative,Measure.restrict_univ,mem_univ,forall_const]
    exact ⟨_,EventuallyEq.rfl,Z.price_derivative (W.live ht)⟩
  have ha := A.price_density_section (prefixTests φ n) (S.tests n) v y
  have he (x : ℝ) : S.density q n ((t,x),y) = q.q (t,x) * (A.fibre v x).u y :=
    ite_eq_left ht
  refine (hq.mul ha).replace (ae_of_all _ fun x => (he x).symm) (ae_of_all _ fun x => ?_)
  change q.q (t,x)*q.score (t,x)*(A.fibre v x).u y +
    q.q (t,x)*((A.fibre v x).u y * A.centeredDx (prefixTests φ n) v x y) =
    S.density q n ((t,x),y) * (q.score (t,x) + A.centeredDx (prefixTests φ n) v x y)
  rw [he]
  ring

include ht in
theorem factor_section (x : ℝ) (g : smoothCompactTests) :
    (∫ y, S.density Z.density n ((t,x),y) * S.Y n ((t,x),y) * g (x,y) ∂d.factor) =
      -(∫ y, S.density Z.density n ((t,x),y) * testDy g (x,y) ∂d.factor) := by
  have he := ((S.W n).family t).factor_test (prefixTests φ n) (S.tests n) (S.θ n t) x g
  simp only [density,Window.joint,ite_eq_left ht,mul_assoc,integral_const_mul]
  simp only [mul_assoc] at he
  exact (congrArg (Z.density.q (t,x) * ·) he).trans (mul_neg _ _)

end Approximation
end
end LSV.Interval
