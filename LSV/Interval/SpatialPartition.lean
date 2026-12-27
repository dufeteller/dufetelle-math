/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SpatialTest
import LSV.Interval.DualEnergy

/-!
# The log-partition is a compact perturbation of a constant

Divide by the partition at parameter zero. The remaining integral is
one plus a smooth compact test projected against a fixed probability
law on the factor. In particular the original compact scalar weak
equation can be used without a cutoff at spatial infinity.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι] {d : Model} {P : Potential d}

def exponentialTest (f : smoothCompactTests) : smoothCompactTests := by
  refine ⟨fun z => exp (f z) - 1,f.property.1.exp.sub contDiff_const,?_⟩
  exact f.property.2.comp_left (g := fun r => exp r - 1) (by simp)

def potentialTest (φ : ι → InteriorTest d) (v : ι → ℝ) (s : ℝ) : smoothCompactTests :=
  ∑ i, (v i / s) • (φ i).φ

theorem potentialTest_apply (φ : ι → InteriorTest d) (v : ι → ℝ) (s : ℝ) (z : ℝ × ℝ) :
    potentialTest φ v s z = (∑ i, v i * (φ i).φ z) / s := by
  change smoothTestValue (potentialTest φ v s) z = _
  rw [potentialTest,map_sum,Finset.sum_apply,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  rfl

namespace Family
variable (A : Family P ι) (φ : ι → InteriorTest d)
  (hφ : A.test = fun i => (φ i).bounded) (v : ι → ℝ)

def relativePartition (x : ℝ) := (A.fibre v x).Z / (A.fibre 0 0).Z

theorem relative_positive (x : ℝ) : 0 < A.relativePartition v x :=
  div_pos (A.fibre v x).Z_pos (A.fibre 0 0).Z_pos

include hφ in
theorem relative_formula (x : ℝ) :
    A.relativePartition v x =
      projectTest (A.fibre 0 0).law (exponentialTest (potentialTest φ v A.scale)) x + 1 := by
  let f := exponentialTest (potentialTest φ v A.scale)
  let m := A.fibre 0 0
  have he (y : ℝ) : m.u y * (f (x,y) + 1) = exp ((A.fibre v x).exponent y) / m.Z := by
    have hz : potentialTest φ v A.scale (x,y) = A.z v x y := by
      simp only [potentialTest_apply,z,hφ,InteriorTest.bounded_apply]
    have h₀ : m.exponent y + A.z v x y = (A.fibre v x).exponent y := by
      simp only [m,Fibre.exponent,fibre,z,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_div]
      ring
    change exp (m.exponent y) / m.Z * (exp (potentialTest φ v A.scale (x,y)) - 1 + 1) = _
    rw [sub_add_cancel,hz,div_mul_eq_mul_div,← exp_add,h₀]
  have hi := test_integrable m.law f x
  have hh : projectTest m.law f x + 1 = ∫ y, f (x,y) + 1 ∂m.law := by
    rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  change _ = projectTest m.law f x + 1
  rw [hh,m.average]
  simp_rw [he]
  rw [integral_div]
  rfl

def deviation (x : ℝ) := A.psi v x - A.psi 0 0

theorem deviation_formula (x : ℝ) :
    A.deviation v x = A.scale * log (A.relativePartition v x) := by
  rw [relativePartition,log_div (A.fibre v x).Z_pos.ne' (A.fibre 0 0).Z_pos.ne',mul_sub]
  rfl

include hφ in
theorem spatial_test :
    ContDiff ℝ ∞ (A.deviation v) ∧ HasCompactSupport (A.deviation v) := by
  let f := exponentialTest (potentialTest φ v A.scale)
  let g := projectTest (A.fibre 0 0).law f
  have he : A.relativePartition v = fun x => g x + 1 := funext (A.relative_formula φ hφ v)
  have hc : ContDiff ℝ ∞ (A.relativePartition v) := by
    rw [he]
    exact (projectTest_smooth _ _).add contDiff_const
  have hh : A.deviation v = fun x => A.scale * log (A.relativePartition v x) :=
    funext (A.deviation_formula v)
  rw [hh]
  refine ⟨contDiff_const.mul (hc.log (fun x => (A.relative_positive v x).ne')),?_⟩
  rw [he]
  exact (projectTest_compact (A.fibre 0 0).law f).comp_left
    (g := fun u => A.scale * log (u+1)) (by simp)

end Family
end
end LSV.Interval
