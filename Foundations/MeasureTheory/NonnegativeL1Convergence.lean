import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# L¹ convergence from nonnegative densities and their masses
-/

open MeasureTheory Filter
open scoped Topology

namespace LSV

/-- Scheffe's argument in real L¹, valid on an infinite measure space. -/
theorem nonnegative_L1_of_mass_convergence {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (fn : ℕ → Ω → ℝ) (f : Ω → ℝ)
    (hfn : ∀ n, Integrable (fn n) μ) (hf : Integrable f μ)
    (hfn0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ fn n x) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x)))
    (hm : Tendsto (fun n => ∫ x, fn n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ))) :
    Tendsto (fun n => ∫ x, |fn n x-f x| ∂μ) atTop (𝓝 0) := by
  have hi (n : ℕ) : Integrable (fun x => min (fn n x) (f x)) μ := by
    apply hf.mono' ((hfn n).aemeasurable.min hf.aemeasurable).aestronglyMeasurable
    filter_upwards [hfn0 n,hf0] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
    exact min_le_right _ _
  have hc := tendsto_integral_of_dominated_convergence (μ := μ) (fun x => f x)
    (fun n => (hi n).aestronglyMeasurable) hf
    (fun n => by
      filter_upwards [hfn0 n,hf0] with x hx hy
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
      exact min_le_right _ _)
    (by
      filter_upwards [ht] with x hx
      simpa using hx.min (tendsto_const_nhds (x := f x)))
  have he (n : ℕ) : (∫ x, |fn n x-f x| ∂μ) =
      (∫ x, fn n x ∂μ)+(∫ x, f x ∂μ)-2*(∫ x, min (fn n x) (f x) ∂μ) := by
    have hd := integral_sub (show Integrable (fun x => fn n x+f x) μ from (hfn n).add hf)
      (show Integrable (fun x => 2*min (fn n x) (f x)) μ from (hi n).const_mul 2)
    rw [integral_add (hfn n) hf, integral_const_mul] at hd
    rw [← hd]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change |fn n x-f x| = fn n x+f x-2*min (fn n x) (f x)
      by_cases hx : fn n x ≤ f x
      · rw [min_eq_left hx, abs_of_nonpos (sub_nonpos.mpr hx)]; ring
      · rw [min_eq_right (le_of_not_ge hx), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))]; ring)
  have h := (hm.add (tendsto_const_nhds (x := ∫ x, f x ∂μ))).sub (hc.const_mul 2)
  have hz : (∫ x, f x ∂μ)+(∫ x, f x ∂μ)-2*(∫ x, f x ∂μ) = 0 := by ring
  simpa only [← he, hz] using h

end LSV
