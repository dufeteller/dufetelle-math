import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Transport of a uniform approximation error through a positive quadrature rule. -/

open MeasureTheory Set Metric
open scoped Interval

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- For a positive rule with the correct total weight, exactness on a
uniform approximant gives twice the interval length times its error. -/
theorem norm_integral_sub_positive_quadrature_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (s : Finset ι) (node weight : ι → ℝ)
    (f p : ℝ → E) {a b ε : ℝ} (hab : a ≤ b)
    (hWeight : ∀ i ∈ s, 0 ≤ weight i) (hMass : (∑ i ∈ s, weight i) = b-a)
    (hNode : ∀ i ∈ s, node i ∈ Icc a b)
    (hF : IntervalIntegrable f volume a b) (hP : IntervalIntegrable p volume a b)
    (hExact : (∫ x in a..b, p x) = ∑ i ∈ s, weight i • p (node i))
    (hError : ∀ x ∈ Icc a b, ‖f x-p x‖ ≤ ε) :
    ‖(∫ x in a..b, f x)-(∑ i ∈ s, weight i • f (node i))‖ ≤ 2*(b-a)*ε := by
  let d := fun x => f x-p x
  have hD : IntervalIntegrable d volume a b := hF.sub hP
  have hI : ‖∫ x in a..b, d x‖ ≤ (b-a)*ε := by
    calc
      _ ≤ ∫ x in a..b, ‖d x‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ _ in a..b, ε :=
        intervalIntegral.integral_mono_on hab hD.norm intervalIntegrable_const hError
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hQ : ‖∑ i ∈ s, weight i • d (node i)‖ ≤ (b-a)*ε := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s, weight i * ε := Finset.sum_le_sum fun i hi => by
        rw [norm_smul, Real.norm_of_nonneg (hWeight i hi)]
        exact mul_le_mul_of_nonneg_left (hError _ (hNode i hi)) (hWeight i hi)
      _ = _ := by rw [← Finset.sum_mul,hMass]
  have he : (∫ x in a..b, f x)-(∑ i ∈ s, weight i • f (node i)) =
      (∫ x in a..b, d x)-(∑ i ∈ s, weight i • d (node i)) := by
    simp only [d,smul_sub,Finset.sum_sub_distrib]
    rw [intervalIntegral.integral_sub hF hP,hExact]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add hI hQ).trans_eq (by ring))

/-- On a panel of half-length `h`, a Taylor tail bounded by
`2 * M / 2^(2*N)` yields the factor eight in the quadrature budget. -/
theorem norm_panel_taylor_quadrature_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (s : Finset ι) (node weight : ι → ℝ)
    (f p : ℝ → E) {c h M : ℝ} (hh : 0 ≤ h) (N : ℕ)
    (hWeight : ∀ i ∈ s, 0 ≤ weight i) (hMass : (∑ i ∈ s, weight i) = 2*h)
    (hNode : ∀ i ∈ s, node i ∈ Icc (c-h) (c+h))
    (hF : IntervalIntegrable f volume (c-h) (c+h))
    (hP : IntervalIntegrable p volume (c-h) (c+h))
    (hExact : (∫ x in (c-h)..(c+h), p x) = ∑ i ∈ s, weight i • p (node i))
    (hError : ∀ x ∈ Icc (c-h) (c+h), ‖f x-p x‖ ≤ 2*M/(2:ℝ)^(2*N)) :
    ‖(∫ x in (c-h)..(c+h), f x)-(∑ i ∈ s, weight i • f (node i))‖ ≤
      8*h*M/(2:ℝ)^(2*N) := by
  refine (norm_integral_sub_positive_quadrature_le s node weight f p (by linarith)
    hWeight (hMass.trans (by ring)) hNode hF hP hExact hError).trans_eq ?_
  ring

/-- A uniform error bound on the full parameter disk controls the
first and second derivatives throughout its half-radius disk. -/
theorem derivative_error_le_on_half_disk (f : ℂ → ℂ) {c z : ℂ} {R E : ℝ}
    (hR : 0 < R) (hz : z ∈ closedBall c (R/2))
    (hf : DifferentiableOn ℂ f (closedBall c R))
    (hE : ∀ w ∈ closedBall c R, ‖f w‖ ≤ E) :
    ‖deriv f z‖ ≤ 2*E/R ∧ ‖iteratedDeriv 2 f z‖ ≤ 8*E/R^2 := by
  have hHalf : 0 < R/2 := half_pos hR
  have hSub : closedBall z (R/2) ⊆ closedBall c R := by
    intro w hw
    apply mem_closedBall.mpr
    exact (dist_triangle w z c).trans (by linarith only [mem_closedBall.mp hw,mem_closedBall.mp hz])
  have hDiff : DiffContOnCl ℂ f (ball z (R/2)) := by
    exact ⟨hf.mono (ball_subset_closedBall.trans hSub),
      hf.continuousOn.mono (closure_ball_subset_closedBall.trans hSub)⟩
  have hSphere (w : ℂ) (hw : w ∈ sphere z (R/2)) : ‖f w‖ ≤ E :=
    hE w (hSub (sphere_subset_closedBall hw))
  constructor
  · refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hHalf hDiff hSphere).trans_eq ?_
    ring
  · refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hHalf hDiff hSphere).trans_eq ?_
    norm_num
    ring

end DufetelleMath.Analysis
