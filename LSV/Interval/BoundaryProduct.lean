/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.PrimitiveTest
import LSV.Interval.BoundaryLimit

/-!
# The boundary cutoff times a planar test

The term involving its first derivative contains both factor and
mixed covariance. The term in its second derivative is exactly one
half of the logarithmic energy times the test.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

def boundaryTest (n : ℕ) : UpperCut where
  f := cutoff n
  g := deriv (cutoff n)
  h := deriv (deriv (cutoff n))
  df s := ((cutoff_contDiff n).differentiable one_ne_zero s).hasDerivAt
  dg s := by
    have hc : ContDiff ℝ (1+1) (cutoff n) :=
      (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_const.sub contDiff_id)
    exact ((contDiff_succ_iff_deriv.mp hc).2.2.differentiable one_ne_zero s).hasDerivAt
  cont := by
    have hc : ContDiff ℝ (1+1) (cutoff n) :=
      (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_const.sub contDiff_id)
    exact (contDiff_succ_iff_deriv.mp hc).2.2.continuous_deriv le_rfl
  N := n+1
  zero _ hs := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs.le)

theorem boundary_eventual (s : ℝ) :
    ∀ᶠ n : ℕ in atTop, cutoff n s = 1 ∧ deriv (cutoff n) s = 0 ∧
      deriv (deriv (cutoff n)) s = 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop s),
    cutoff_eventually s] with n hn he
  have hh : cutoff n =ᶠ[𝓝 s] fun _ => (1:ℝ) := by
    filter_upwards [gt_mem_nhds hn] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith)
  exact ⟨he.1,he.2,by rw [hh.deriv.deriv_eq]; simp⟩

namespace Potential
variable (P : Potential d) (p : Cylinder → ℝ) (f : smoothCompactTests)

def logFlux (w : Point) :=
  (d.eta w * P.phiY (ty w)) *
    (d.eta w * testDy f w.2 + d.rho w * sqrt (d.variance p w) * testDx f w.2)

def edgeRate (n : ℕ) (w : Point) :=
  cutoff n (P.phi (ty w)) * d.planar p f w +
  deriv (cutoff n) (P.phi (ty w)) * (P.action w * f w.2 + P.logFlux p f w) +
  deriv (deriv (cutoff n)) (P.phi (ty w)) * (P.energy w / 2 * f w.2)

theorem edge_profile (n : ℕ) :
    ∃ J : FactorTest d,
      (∀ w ∈ d.domain, J.u (ty w) = cutoff n (P.phi (ty w))) ∧
      ∀ w ∈ d.domain, J.rate p f w = P.edgeRate p f n w := by
  obtain ⟨J,hJ⟩ := (boundaryTest n).realization P
  refine ⟨J,fun _ hw => (hJ _ hw.1 _ hw.2).1,fun w hw => ?_⟩
  obtain ⟨hu,ht,hy,he⟩ := hJ w.1 hw.1 w.2.2 hw.2
  unfold FactorTest.rate edgeRate action energy logFlux Model.transport Model.curvature ty
  rw [hu,ht,hy,he]
  simp only [boundaryTest,Model.cross]
  ring

theorem logFlux_integrable
    (hi : Integrable (fun w => |d.eta w * P.phiY (ty w)| *
      (d.eta w + sqrt (d.variance p w))) (d.occupation p)) (hp : Measurable p) :
    Integrable (P.logFlux p f) (d.occupation p) := by
  have mt : Measurable ty := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have mv := ((d.measurable_effective hp).comp measurable_cylinderPoint).sqrt
  have hm := d.meta'.mul ((P.my.comp mt).div (P.mU.comp mt))
  have hg (g : smoothCompactTests) : Measurable (fun w : Point => g w.2) :=
    g.property.1.continuous.measurable.comp measurable_snd
  obtain ⟨M,hM⟩ := (testDy f).property.2.exists_bound_of_continuous (testDy f).property.1.continuous
  obtain ⟨N,hN⟩ := (testDx f).property.2.exists_bound_of_continuous (testDx f).property.1.continuous
  have hmf : Measurable (P.logFlux p f) := hm.mul
    ((d.meta'.mul (hg (testDy f))).add ((d.mrho.mul mv).mul (hg (testDx f))))
  apply (hi.mul_const (max M N)).mono' hmf.aestronglyMeasurable
  filter_upwards [d.occupation_domain p] with w hw
  have hη : 0 ≤ d.eta w := (d.eta_pos _ hw.1 w.2.1 _ hw.2).le
  have hρ : ‖d.rho w‖ ≤ 1 := (d.correlation _ hw.1 _ _ hw.2).trans d.rho_lt.le
  unfold logFlux
  rw [norm_mul,Real.norm_eq_abs,mul_assoc _ _ (max M N)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg hη,Real.norm_of_nonneg (sqrt_nonneg _),
    add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _)) hη)
    (mul_le_mul (mul_le_of_le_one_left (sqrt_nonneg _) hρ)
      ((hN _).trans (le_max_right _ _)) (norm_nonneg _) (sqrt_nonneg _))

end Potential
end
end LSV.Interval
