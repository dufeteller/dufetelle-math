import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Basis.Fin

/-! Higher differentiability from directional derivatives along a finite basis. -/

open Module
open scoped BigOperators ContDiff

namespace DufetelleMath.Analysis

/-- A differentiable function gains one order of regularity if its derivative evaluated
in each direction of a finite basis has the lower order of regularity. -/
theorem contDiff_succ_of_fderiv_basis
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {ι : Type*} [Fintype ι]
    (b : Basis ι 𝕜 E) {n : ℕ∞ω} (hn : n ≠ ω) {f : E → F}
    (hf : Differentiable 𝕜 f)
    (hb : ∀ i, ContDiff 𝕜 n (fun x => fderiv 𝕜 f x (b i))) :
    ContDiff 𝕜 (n + 1) f := by
  let : FiniteDimensional 𝕜 E := Module.Finite.of_basis b
  refine contDiff_succ_iff_fderiv_apply.mpr ⟨hf, fun h => (hn h).elim, ?_⟩
  intro v
  have he : (fun x => fderiv 𝕜 f x v) =
      fun x => ∑ i, b.repr v i • fderiv 𝕜 f x (b i) := by
    funext x
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul]
  rw [he]
  exact ContDiff.sum (fun i _ => (hb i).const_smul _)

/-- In the real plane, the two coordinate derivatives suffice for the
finite-basis criterion. -/
theorem contDiff_succ_of_real_prod_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ∞ω} (hn : n ≠ ω) {f : ℝ × ℝ → F}
    (hf : Differentiable ℝ f)
    (hx : ContDiff ℝ n (fun x => fderiv ℝ f x (1, 0)))
    (hy : ContDiff ℝ n (fun x => fderiv ℝ f x (0, 1))) :
    ContDiff ℝ (n + 1) f := by
  refine contDiff_succ_of_fderiv_basis (Basis.finTwoProd ℝ) hn hf ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simpa only [Basis.finTwoProd_zero] using hx
  · simpa only [Basis.finTwoProd_one] using hy

end DufetelleMath.Analysis
