import Mathlib.Analysis.Normed.Operator.Basic

/-! Assembling a bounded solve from compatible equations and their uniform estimate. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {ι X Y : Type*} {Z : ι → Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]

/-- A uniquely determined compatible solution with a uniform norm estimate
induces a bounded linear inverse on the data space. -/
theorem exists_continuousLinearMap_of_compatible_solves
    (A : ∀ i, Y →L[ℝ] Z i) (B : ∀ i, X →L[ℝ] Z i)
    (hInj : ∀ y z, (∀ i, A i y = A i z) → y = z)
    {K : ℝ} (hK : 0 ≤ K)
    (hSolve : ∀ x, ∃ y, (∀ i, A i y = B i x) ∧ ‖y‖ ≤ K*‖x‖) :
    ∃ S : X →L[ℝ] Y, (∀ i, (A i).comp S = B i) ∧ ‖S‖ ≤ K := by
  choose f hf hb using hSolve
  let L : X →ₗ[ℝ] Y :=
    { toFun := f
      map_add' x y := hInj _ _ (by
        intro i
        simp only [hf, map_add])
      map_smul' r x := hInj _ _ (by
        intro i
        simp only [hf, map_smul, RingHom.id_apply]) }
  let S := L.mkContinuous K hb
  refine ⟨S, ?_, L.mkContinuous_norm_le hK hb⟩
  intro i
  ext x
  exact hf x i

end DufetelleMath.Analysis
