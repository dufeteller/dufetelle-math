import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! A contraction gives mesh-independent convergence from strong
approximation by the quote projection. -/

open Filter Set
open scoped NNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtracting the projected nonlinear fixed-point equation gives the
exact stability constant of the approximation. -/
theorem norm_projected_contraction_sub_le
    (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    {s : Set E} {q : ℝ≥0} (hq : q < 1) (N : E → E)
    (hN : LipschitzOnWith q N s) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hxEq : N x = x) (hyEq : P (N y) = y) :
    ‖y-x‖ ≤ ‖P x-x‖/(1-(q:ℝ)) := by
  have hQ : (q:ℝ) < 1 := by exact_mod_cast hq
  have he : y-P x = P (N y-N x) := by rw [map_sub,hxEq,hyEq]
  have hLip := hN.dist_le_mul y hy x hx
  rw [dist_eq_norm,dist_eq_norm] at hLip
  have hErr : ‖y-P x‖ ≤ (q:ℝ)*‖y-x‖ := by
    rw [he]
    exact (hP _).trans hLip
  have hTri : ‖y-x‖ ≤ ‖y-P x‖+‖P x-x‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (y-P x) (P x-x)
  rw [le_div_iff₀ (sub_pos.mpr hQ)]
  linarith only [hErr,hTri]

/-- A fixed calibrated curve is approximated strongly by projected
calibrations whenever the same contraction applies on all grids. -/
theorem tendsto_projected_contraction
    (P : ℕ → E →L[ℝ] E) (hP : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    {s : Set E} {q : ℝ≥0} (hq : q < 1) (N : E → E)
    (hN : LipschitzOnWith q N s) {x : E} (hx : x ∈ s) (hxEq : N x = x)
    (y : ℕ → E) (hy : ∀ n, y n ∈ s) (hyEq : ∀ n, P n (N (y n)) = y n)
    (hProjection : Tendsto (fun n => P n x) atTop (𝓝 x)) :
    Tendsto y atTop (𝓝 x) := by
  have hN₀ : Tendsto (fun n => ‖P n x-x‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hProjection.sub_const x).norm
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_projected_contraction_sub_le (P n) (hP n) hq N hN hx (hy n) hxEq (hyEq n))
  simpa only [zero_div] using hN₀.div_const (1-(q:ℝ))

end DufetelleMath.Analysis
