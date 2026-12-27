/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.KernelBalance

/-!
# Four terms of the smoothed weak identity

After transferring the derivatives, the bounds on the smoothed
profiles are independent of the radius of the kernel.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

theorem Balance.congr {F A G R : Point → ℝ} (h : Balance d μ C m F A)
    (he : ∀ w : Point, w.1 ∈ Icc 0 d.T → F w = G w) (ha : A =ᵐ[m] R) :
    Balance d μ C m G R := by
  have hh (t : ℝ) (ht : t ∈ Icc 0 d.T) : (fun z => F (t,z)) = (fun z => G (t,z)) :=
    funext fun _ => he _ ht
  have h₀ := hh 0 ⟨le_rfl,d.T_pos.le⟩
  refine ⟨h₀ ▸ h.start,fun t ht => ?_,h.rate.congr ha,fun t ht => ?_⟩
  · rw [← hh t ht]
    exact h.endpoint t ht
  rw [← hh t ht,← h₀,← integral_congr_ae (ae_restrict_of_ae ha)]
  exact h.identity t ht

open FactorKernel

namespace FactorTest
variable (J : FactorTest d) (p : Cylinder → ℝ) (f : smoothCompactTests)
  (b : Bump)

def smoothedRate (w : Point) :=
  convolved b J.ut w * f w.2 + (convolved b J.u w * d.planar p f w +
    convolved b J.uy w * d.transport p f w + convolved b J.uyy w * d.curvature f w)

theorem rate_average {w : Point} (ht : w.1 ∈ Icc 0 d.T) :
    (∫ a, J.rateTerm p f b a w ∂J.centers) = J.smoothedRate p f b w := by
  have aux {u : ℝ × ℝ → ℝ} (hu : Profile d J.K u) {k : ℝ → ℝ}
      (hk : Continuous k) (v : ℝ) :
      Integrable (fun a => kernelWeight u k a w * v) J.centers :=
    (((hu.space ht).mul (hk.comp (continuous_const.sub continuous_id))).mul
      continuous_const).continuousOn.integrableOn_compact J.compact
  have hk := (smooth b).continuous
  have hd := (contDiff_infty_iff_deriv.mp (smooth b)).2
  have he := (contDiff_infty_iff_deriv.mp hd).2
  have h₁ := aux J.time hk (f w.2)
  have h₂ := aux J.value hk (d.planar p f w)
  have h₃ := aux J.value hd.continuous (d.transport p f w)
  have h₄ := aux J.value he.continuous (d.curvature f w)
  obtain ⟨hy,hyy⟩ := transfer b (J.value.space ht) (J.first.space ht) (J.second.space ht)
    (J.value.support J.compact ht) (J.first.support J.compact ht) (J.second.support J.compact ht)
    (J.dy _ ht) (J.dyy _ ht) (J.value.outside _ ht) w.2.2
  unfold rateTerm
  rw [integral_add h₁ ((h₂.fun_add h₃).fun_add h₄),integral_add (h₂.fun_add h₃) h₄,
    integral_add h₂ h₃,integral_mul_const,integral_mul_const,integral_mul_const,integral_mul_const]
  unfold kernelWeight centers
  rw [J.time.averaged b ht,J.value.averaged b ht,hy,hyy]
  rfl

theorem smoothed_balance [IsFiniteMeasure (d.occupation p)]
    (h : InteriorEquation P μ Q p C)
    (hs : ∀ a ∈ J.K, tsupport (fun y => kernel b (y-a)) ⊆ d.I) :
    Balance d μ C (d.occupation p) (fun w => convolved b J.u w * f w.2)
      (J.smoothedRate p f b) := by
  apply (J.averaged_balance p f b h hs).congr
  · intro w hw
    unfold valueTerm centers kernelWeight
    rw [integral_mul_const,J.value.averaged b hw]
  exact (d.occupation_domain p).mono fun _ hw => J.rate_average p f b hw.1

end FactorTest
end
end LSV.Interval
