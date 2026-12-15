import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic

/-! The finite stage of the fallback search through a dense family of trial controls. -/

open Filter Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Check the first `stage+1` trials with the stage's rational
upper bounds on their calibration residuals. -/
def finiteResidualSearch (upper : ℕ → ℕ → ℚ) (tolerance : ℚ) (stage : ℕ) : Bool :=
  (List.range (stage+1)).any fun i => decide (upper i stage < tolerance)

/-- Acceptance gives an actual residual below tolerance for some trial. -/
theorem finiteResidualSearch_sound {E : Type*} (trial : ℕ → E) (residual : E → ℝ)
    (upper : ℕ → ℕ → ℚ) (tolerance : ℚ) (stage : ℕ)
    (hUpper : ∀ i n, residual (trial i) ≤ (upper i n:ℝ))
    (hCheck : finiteResidualSearch upper tolerance stage = true) :
    ∃ i ≤ stage, residual (trial i) < (tolerance:ℝ) := by
  obtain ⟨i,hi,ha⟩ := List.any_eq_true.mp hCheck
  exact ⟨i,Nat.lt_succ_iff.mp (List.mem_range.mp hi),
    (hUpper i stage).trans_lt (by exact_mod_cast of_decide_eq_true ha)⟩

/-- Dense trials near a zero residual and converging upper oracles
ensure the rational search accepts at every sufficiently fine stage. -/
theorem eventually_finiteResidualSearch_accepts {E : Type*} [TopologicalSpace E]
    (trial : ℕ → E) (residual : E → ℝ) (upper : ℕ → ℕ → ℚ) {root : E}
    (hDense : root ∈ closure (range trial)) (hC : ContinuousAt residual root)
    (hZero : residual root = 0)
    (hEval : ∀ i, Tendsto (fun n => (upper i n:ℝ)) atTop (𝓝 (residual (trial i))))
    {tolerance : ℚ} (hTol : 0 < tolerance) :
    ∀ᶠ n : ℕ in atTop, finiteResidualSearch upper tolerance n = true := by
  have ht : 0 < (tolerance:ℝ) := by exact_mod_cast hTol
  have hNear : residual ⁻¹' Iio (tolerance:ℝ) ∈ 𝓝 root :=
    hC (Iio_mem_nhds (hZero ▸ ht))
  obtain ⟨value,hValue,⟨i,rfl⟩⟩ := mem_closure_iff_nhds.mp hDense _ hNear
  have hResidual : residual (trial i) < (tolerance:ℝ) := hValue
  have hEnough : ∀ᶠ n : ℕ in atTop, (upper i n:ℝ) < (tolerance:ℝ) :=
    hEval i (Iio_mem_nhds hResidual)
  filter_upwards [hEnough,eventually_ge_atTop i] with n hUpper hn
  apply List.any_eq_true.mpr
  exact ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hn),
    decide_eq_true (by exact_mod_cast hUpper)⟩

end DufetelleMath.Analysis
