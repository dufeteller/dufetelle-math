import LSV.Heston.Approximation.Coefficients
import LSV.Heston.CIR.GeneratorAlgebra
import LSV.Classical.OriginalWholeSpaceLawEquation

/-! Generator of a test of the physical CIR factor in logarithmic coordinates. -/

set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open HestonPreparation

private theorem factor_test_partials (g : ℝ → ℝ) (hg : Differentiable ℝ g) :
    partialX (fun w : ℝ × ℝ => g w.2) = 0 ∧
    partialY (fun w : ℝ × ℝ => g w.2) = (fun w => deriv g w.2) := by
  have hd (w : ℝ × ℝ) :=
    ((hg w.2).hasDerivAt.hasFDerivAt.comp w hasFDerivAt_snd).fderiv
  constructor
  · funext w
    change fderiv ℝ (g ∘ Prod.snd) w (1, 0) = 0
    rw [hd]
    simp
  · funext w
    change fderiv ℝ (g ∘ Prod.snd) w (0, 1) = deriv g w.2
    rw [hd]
    simp

private theorem factor_test_derivatives (f : ℝ → ℝ)
    (hf : ∀ y > 0, DifferentiableAt ℝ f y)
    (hf' : ∀ y > 0, DifferentiableAt ℝ (deriv f) y) :
    let g := fun z : ℝ => f (Real.exp z)
    Differentiable ℝ g ∧
    Differentiable ℝ (deriv g) ∧
    (∀ z, deriv g z = Real.exp z * deriv f (Real.exp z)) ∧
    (∀ z, deriv (deriv g) z =
      Real.exp z * deriv f (Real.exp z) + (Real.exp z)^2 * deriv (deriv f) (Real.exp z)) := by
  intro g
  have hg (z : ℝ) : HasDerivAt g (deriv f (Real.exp z) * Real.exp z) z :=
    (hf _ (Real.exp_pos z)).hasDerivAt.comp z (Real.hasDerivAt_exp z)
  have heq : deriv g = fun z => deriv f (Real.exp z) * Real.exp z :=
    funext fun z => (hg z).deriv
  have hg' (z : ℝ) : HasDerivAt (deriv g)
      (deriv (deriv f) (Real.exp z) * Real.exp z * Real.exp z +
        deriv f (Real.exp z) * Real.exp z) z := by
    rw [heq]
    exact ((hf' _ (Real.exp_pos z)).hasDerivAt.comp z (Real.hasDerivAt_exp z)).mul
      (Real.hasDerivAt_exp z)
  refine ⟨fun z => (hg z).differentiableAt, fun z => (hg' z).differentiableAt,
    fun z => (hg z).deriv.trans (mul_comm _ _), ?_⟩
  intro z
  rw [(hg' z).deriv]
  ring


/-- The factor generator comes from the actual calibrated LSV coefficients.
For a test of `exp z` alone, the price and mixed derivatives vanish. -/
theorem regularized_cir_generator (A : LocalVariance) (P : CIRParameters) (n : ℕ)
    (p : ℝ × (ℝ × ℝ) → ℝ) (f : ℝ → ℝ)
    (hf : ∀ y > 0, DifferentiableAt ℝ f y)
    (hf' : ∀ y > 0, DifferentiableAt ℝ (deriv f) y) (t x z : ℝ) :
    (regularized_coefficients A P n).wholeSpaceGenerator p
      (fun w : ℝ × ℝ => f (Real.exp w.2)) (t, (x, z)) =
      P.kappa * (P.theta - Real.exp z) * deriv f (Real.exp z) +
      (P.xi ^ 2 * (Real.exp z) ^ 2 / (Real.exp z + epsilon n)) / 2 *
        deriv (deriv f) (Real.exp z) := by
  let g := fun w : ℝ => f (Real.exp w)
  obtain ⟨hg, hg', hg₁, hg₂⟩ := factor_test_derivatives f hf hf'
  obtain ⟨hX, hY⟩ := factor_test_partials g hg
  have hYY := (factor_test_partials (deriv g) hg').2
  change (regularized_coefficients A P n).wholeSpaceGenerator p
    (fun w : ℝ × ℝ => g w.2) (t, (x, z)) = _
  unfold OriginalLSVCoefficientValues.wholeSpaceGenerator
  change _ * (partialX (partialX (fun w : ℝ × ℝ => g w.2)) (x, z) -
    partialX (fun w : ℝ × ℝ => g w.2) (x, z)) / 2 +
    _ * partialY (partialX (fun w : ℝ × ℝ => g w.2)) (x, z) +
    regularizedEta P.xi (epsilon n) (Real.exp z) ^ 2 *
      partialY (partialY (fun w : ℝ × ℝ => g w.2)) (x, z) / 2 +
    regularizedDrift P.kappa P.theta P.xi (epsilon n) (Real.exp z) *
      partialY (fun w : ℝ × ℝ => g w.2) (x, z) = _
  rw [hX, hY, hYY]
  have h0X : partialX (0 : ℝ × ℝ → ℝ) (x, z) = 0 := by simp [partialX]
  have h0Y : partialY (0 : ℝ × ℝ → ℝ) (x, z) = 0 := by simp [partialY]
  simp only [h0X, h0Y, Pi.zero_apply, sub_self, mul_zero, zero_div, zero_add]
  rw [hg₁ z, hg₂ z]
  rw [regularized_eta_square P.xi (epsilon n) (Real.exp z) (epsilon_pos n) (Real.exp_pos z)]
  have he := factor_generator_chain P.kappa P.theta P.xi (epsilon n) (Real.exp z)
    (deriv f (Real.exp z)) (deriv (deriv f) (Real.exp z)) (Real.exp_pos z)
  have hy : 0 < Real.exp z + epsilon n := add_pos (Real.exp_pos z) (epsilon_pos n)
  unfold logDrift etaSq at he
  unfold regularizedDrift
  rw [show P.xi ^ 2 / (2 * (Real.exp z + epsilon n)) =
      P.xi ^ 2 / (Real.exp z + epsilon n) / 2 by
    field_simp [hy.ne']]
  linear_combination he

end
end LSV.Heston
