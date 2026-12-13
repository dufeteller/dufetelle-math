import DufetelleMath.MathematicalFinance.CIRConcentrationScaling
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Spatial energy bounds for the separable test of the CIR concentration. -/

open MeasureTheory

namespace DufetelleMath.MathematicalFinance

/-- The spatial energy of a separated test has an exact price-width
scaling. The undifferentiated and factor-derivative parts scale with the
width, and the horizontal derivative part scales with its reciprocal. -/
theorem cirConcentration_separatedTest_energy_eq {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (m η g g' : Y → ℝ) (L L' : ℝ → ℝ) (x₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hL : Integrable (fun x => (L x)^2)) (hL' : Integrable (fun x => (L' x)^2))
    (hg : Integrable (fun y => (g y)^2) ν) (hmg : Integrable (fun y => m y*(g y)^2) ν)
    (hη : Integrable (fun y => (η y*g' y)^2) ν) (hm : ∀ᵐ y ∂ν, 0 ≤ m y) :
    let A := ∫ x, (L x)^2
    let B := ∫ x, (L' x)^2
    let G := ∫ y, (g y)^2 ∂ν
    let M := ∫ y, m y*(g y)^2 ∂ν
    let H := ∫ y, (η y*g' y)^2 ∂ν
    let energy := ∫ x, ∫ y, (L ((x-x₀)/ℓ))^2*(g y)^2+
      (L' ((x-x₀)/ℓ)/ℓ)^2*(m y*(g y)^2)+(L ((x-x₀)/ℓ))^2*(η y*g' y)^2 ∂ν
    energy = ℓ*A*(G+H)+(B/ℓ)*M ∧
      Real.sqrt energy ≤ Real.sqrt (A*(G+H)+B*M)/Real.sqrt ℓ := by
  intro A B G M H energy
  let d := fun x => (L ((x-x₀)/ℓ))^2
  let e := fun x => (L' ((x-x₀)/ℓ)/ℓ)^2
  have hScale {f : ℝ → ℝ} (hf : Integrable f) : Integrable (fun x => f ((x-x₀)/ℓ)) := by
    have h := (hf.comp_mul_right' (inv_ne_zero hℓ.ne')).comp_add_right (-x₀)
    simpa only [sub_eq_add_neg,div_eq_mul_inv] using h
  have hd : Integrable d := hScale hL
  have he : Integrable e := by simpa only [e,div_pow] using (hScale hL').div_const (ℓ^2)
  have heq (x : ℝ) :
      (∫ y, d x*(g y)^2+e x*(m y*(g y)^2)+d x*(η y*g' y)^2 ∂ν) = d x*G+e x*M+d x*H := by
    rw [integral_add (f := fun y => d x*(g y)^2+e x*(m y*(g y)^2)) (g := fun y => d x*(η y*g' y)^2)
      ((hg.const_mul _).add (hmg.const_mul _)) (hη.const_mul _),
      integral_add (f := fun y => d x*(g y)^2) (g := fun y => e x*(m y*(g y)^2))
        (hg.const_mul _) (hmg.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul]
  have hAcross : energy = ℓ*A*(G+H)+(B/ℓ)*M := by
    change (∫ x, ∫ y, d x*(g y)^2+e x*(m y*(g y)^2)+d x*(η y*g' y)^2 ∂ν) = _
    simp_rw [heq]
    rw [integral_add (f := fun x => d x*G+e x*M) (g := fun x => d x*H)
      ((hd.mul_const _).add (he.mul_const _)) (hd.mul_const _),
      integral_add (f := fun x => d x*G) (g := fun x => e x*M) (hd.mul_const _) (he.mul_const _),
      integral_mul_const,integral_mul_const,integral_mul_const]
    have hD : (∫ x, d x) = ℓ*A := integral_translated_dilated_profile (fun x => (L x)^2) x₀ hℓ
    have hE : (∫ x, e x) = B/ℓ := by
      simp_rw [e,div_pow,integral_div,integral_translated_dilated_profile (fun x => (L' x)^2) x₀ hℓ]
      change ℓ*B/ℓ^2 = B/ℓ
      field_simp
    rw [hD,hE]
    ring
  refine ⟨hAcross,?_⟩
  have hG₀ : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hH₀ : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  have hM₀ : 0 ≤ M := integral_nonneg_of_ae (hm.mono fun y hy => mul_nonneg hy (sq_nonneg _))
  have hA₀ : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB₀ : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ A*(G+H)+B*M := add_nonneg (mul_nonneg hA₀ (add_nonneg hG₀ hH₀)) (mul_nonneg hB₀ hM₀)
  have hx : ℓ^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hℓ.le hℓ₁ 2
  rw [← Real.sqrt_div hC,hAcross]
  apply Real.sqrt_le_sqrt
  apply (le_div_iff₀ hℓ).mpr
  have h := mul_le_mul_of_nonneg_right hx (mul_nonneg hA₀ (add_nonneg hG₀ hH₀))
  calc
    (ℓ*A*(G+H)+(B/ℓ)*M)*ℓ = ℓ^2*(A*(G+H))+B*M := by field_simp
    _ ≤ A*(G+H)+B*M := add_le_add (by simpa only [one_mul] using h) (le_refl _)

/-- A smooth compact price test with distinct values at two points has
strictly positive Dirichlet energy. -/
theorem cirConcentration_testDirichletEnergy_pos {L : ℝ → ℝ}
    (hL : ContDiff ℝ 1 L) (hs : HasCompactSupport L) {a b : ℝ} (hab : a < b) (hLne : L a ≠ L b) :
    0 < ∫ x, (deriv L x)^2 := by
  obtain ⟨c,_,he⟩ := exists_deriv_eq_slope L hab hL.continuous.continuousOn
    ((hL.differentiable (by norm_num)).differentiableOn)
  have hd : deriv L c ≠ 0 := by
    rw [he]
    exact div_ne_zero (sub_ne_zero.mpr hLne.symm) (sub_pos.mpr hab).ne'
  have hC : Continuous (fun x => (deriv L x)^2) := hL.continuous_deriv_one.pow 2
  have hCS : HasCompactSupport (fun x => (deriv L x)^2) := by
    simpa only [Function.comp_def] using hs.deriv.comp_left (g := fun r : ℝ => r^2) (by norm_num)
  exact integral_pos_of_integrable_nonneg_nonzero hC (hC.integrable_of_hasCompactSupport hCS)
    (fun x => sq_nonneg _) (pow_ne_zero _ hd)

end DufetelleMath.MathematicalFinance
