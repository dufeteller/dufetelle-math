/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.CommonLaw
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! moment preservation at every time on the same path law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
theorem positive_moment_of_narrow_limit
    (μn : ℕ → ProbabilityMeasure (ℝ × ℝ)) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hμ : Tendsto μn atTop (𝓝 μ)) (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) (h0 : 0 ≤ f) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ n : ℕ, Integrable f (μn n : Measure (ℝ × ℝ)) ∧
      (∫ z, f z ∂(μn n : Measure (ℝ × ℝ))) ≤ B) :
    Integrable f (μ : Measure (ℝ × ℝ)) ∧
      (∫ z, f z ∂(μ : Measure (ℝ × ℝ))) ≤ B := by
  have hn := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (μ : Measure (ℝ × ℝ))) (μs := fun n => (μn n : Measure (ℝ × ℝ)))
    hf h0 (fun _ hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG)
  have he (n : ℕ) : (∫⁻ z, ENNReal.ofReal (f z) ∂(μn n : Measure (ℝ × ℝ))) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hb n).1 (ae_of_all _ h0)]
    exact ENNReal.ofReal_le_ofReal (hb n).2
  have hh : (∫⁻ z, ENNReal.ofReal (f z) ∂(μ : Measure (ℝ × ℝ))) ≤ ENNReal.ofReal B := by
    apply hn.trans
    refine liminf_le_of_le (hf := ?_) (h := ?_)
    · exact ⟨0,Eventually.of_forall (fun _ => zero_le)⟩
    intro b hb'
    obtain ⟨n,h⟩ := hb'.exists
    exact h.trans (he n)
  have hi : Integrable f (μ : Measure (ℝ × ℝ)) :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2
      (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 hh

/-- Transfer a uniform moment on the entire approximation family to
all time marginals of the single common limit. In log coordinates the
positive and inverse physical powers are continuous exponentials. -/
theorem positive_common_limit_moment
    {T : ℝ} {hT : 0 < T}
    {Qn : ℕ → ProbabilityMeasure (PositivePath T)}
    {pn : ℕ → PositiveSpaceTime → ℝ} {μlog : ProbabilityMeasure (ℝ × ℝ)}
    {q : Icc (0 : ℝ) T → ProbabilityMeasure ℝ}
    (L : PositiveCommonLimit T hT Qn pn μlog q)
    (r B : ℝ) (hB : 0 ≤ B)
    (h : ∀ n (t : Icc (0 : ℝ) T),
      let μ := planarPathMarginal T hT.le (Qn n) t
      Integrable (fun z : ℝ × ℝ => Real.exp (r*z.2)) (μ : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (r*z.2) ∂(μ : Measure (ℝ × ℝ))) ≤ B) :
    ∀ t : Icc (0 : ℝ) T,
      let μ := planarPathMarginal T hT.le L.pathLaw t
      Integrable (fun z : ℝ × ℝ => Real.exp (r*z.2)) (μ : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (r*z.2) ∂(μ : Measure (ℝ × ℝ))) ≤ B := by
  intro t
  exact positive_moment_of_narrow_limit _ _ (L.marginal_convergence t) _
    (by fun_prop) (fun _ => (Real.exp_pos _).le) B hB (fun n => h (L.index n) t)

end
end LSV.PositiveFactor.Scaffold
