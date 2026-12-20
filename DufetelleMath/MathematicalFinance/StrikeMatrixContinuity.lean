import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Constructions

/-! Stability of a full-rank put quote matrix under strike perturbations. -/

open Set Filter
open scoped Topology BigOperators

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A square quote matrix with continuous row coordinates remains full
rank for every coordinatewise sufficiently close strike selection. -/
theorem exists_strike_radius_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι → ℝ → ι → ℝ) (hrow : ∀ i j, Continuous (fun k => row i k j))
    (k : ι → ℝ) (hk : (Matrix.of fun i j => row i (k i) j).det ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ l : ι → ℝ, (∀ i, |l i-k i| < r) →
      (Matrix.of fun i j => row i (l i) j).det ≠ 0 := by
  let d (l : ι → ℝ) := (Matrix.of fun i j => row i (l i) j).det
  have hd : Continuous d := by
    change Continuous (fun l : ι → ℝ => (Matrix.of fun i j => row i (l i) j).det)
    have hc (i j : ι) : Continuous (fun l : ι → ℝ => row i (l i) j) := (hrow i j).comp (continuous_apply i)
    simp only [Matrix.det_apply',Matrix.of_apply]
    exact continuous_finsetSum _ (fun σ _ => continuous_const.mul
      (continuous_finsetProd _ (fun i _ => hc (σ i) i)))
  have he : {l | d l ≠ 0} ∈ 𝓝 k :=
    (isClosed_eq hd continuous_const).isOpen_compl.mem_nhds hk
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r,hr,fun l hl => hB ?_⟩
  exact Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr (fun i => (Real.dist_eq _ _).symm ▸ hl i))

end DufetelleMath.MathematicalFinance
