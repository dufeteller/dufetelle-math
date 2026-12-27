/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.GeneratorAlgebra
import LSV.Heston.Estimates.EntropySourceAlgebra

/-! Transfer from the actual integrated generator identity to the defect budget.
The caller must prove that identity for its own approximating law and must
establish uniform inverse moments strictly below ν. -/
set_option autoImplicit false
open MeasureTheory
namespace LSV.PositiveFactor.Scaffold
noncomputable section

/-- The measure is the occupation measure of a single selected approximant.
`evolution` is the generator identity for ε/y, `I₀` and `Iₜ` are its endpoint
expectations. Integrability at fixed index is sufficient, not a uniform
inverse-second-moment estimate. -/
theorem integrated_defect_of_evolution {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) (D U V G : Ω → ℝ) (A B S ε α I₀ Iₜ : ℝ)
    (hD : Integrable D m) (hU : Integrable U m) (hV : Integrable V m)
    (hG : Integrable G m) (hIt : 0 ≤ Iₜ)
    (evolution : Iₜ = I₀ + ∫ w, G w ∂m)
    (hpoint : ∀ᵐ w ∂m, G w ≤ -A*D w + B*ε*U w + S^2*ε^α*V w) :
    A*(∫ w, D w ∂m) ≤ I₀ + B*ε*(∫ w, U w ∂m) +
      S^2*ε^α*(∫ w, V w ∂m) := by
  have hd := hD.const_mul (-A)
  have hu := hU.const_mul (B*ε)
  have hv := hV.const_mul (S^2*ε^α)
  have hc := integral_mono_ae hG ((hd.add hu).add hv) hpoint
  have hs : (∫ w, -A * D w + B * ε * U w + S ^ 2 * ε ^ α * V w ∂m) =
      -A * (∫ w, D w ∂m) + (B * ε) * (∫ w, U w ∂m) +
        (S ^ 2 * ε ^ α) * (∫ w, V w ∂m) := by
    calc
      _ = (∫ w, -A * D w + B * ε * U w ∂m) +
          (∫ w, S ^ 2 * ε ^ α * V w ∂m) := integral_add (hd.add hu) hv
      _ = _ := by rw [integral_add hd hu, integral_const_mul, integral_const_mul,
        integral_const_mul]
  change (∫ w, G w ∂m) ≤ ∫ w, -A * D w + B * ε * U w + S ^ 2 * ε ^ α * V w ∂m at hc
  rw [hs] at hc
  linarith only [hc,evolution,hIt]

/-- Convert the compensated estimate to an explicit ε^α budget, once the
first and (1+α)-th inverse moment occupation bounds have been proved. -/
theorem defect_rate (A B S ε α J M₀ M₁ Mα C₀ C₁ Cα : ℝ)
    (hA : 0 < A) (hB : 0 ≤ B) (he : 0 < ε) (he1 : ε ≤ 1)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (h₀ : M₀ ≤ C₀) (h₁ : M₁ ≤ C₁) (h₂ : Mα ≤ Cα)
    (hJ : A*J ≤ ε*M₀+B*ε*M₁+S^2*ε^α*Mα) :
    J ≤ ((C₀+B*C₁+S^2*Cα)/A)*ε^α := by
  have heα : 0 ≤ ε^α := Real.rpow_nonneg he.le _
  have hεα : ε ≤ ε^α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge he he1 hα1
  have hM₀ := mul_le_mul_of_nonneg_left h₀ he.le
  have hM₁ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hB he.le)
  have hMα := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (sq_nonneg S) heα)
  have hC₀' := mul_le_mul_of_nonneg_right hεα hC₀
  have hC₁' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hεα hC₁) hB
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hA).2
  nlinarith only [hJ,hM₀,hM₁,hMα,hC₀',hC₁']

/-- Isolate the singular correction common to both entropy sources (14.23).
This is the existing scalar estimate, with the local value of s instead of ξ. -/
theorem entropy_correction_square (s y ε q : ℝ) (hy : 0 < y)
    (he : 0 ≤ ε) (hq : 0 < q) (hq2 : q^2=y+ε) :
    (s*ε/(2*q^3))^2 ≤ s^2/(4*y) :=
  LSV.HestonPreparation.source_correction_square_bound s y ε q hy he hq hq2

/-- A purely algebraic separation of the two sources. N is the first
numerator of k in (14.23), U = μ sqrt(y+ε)/(sy), W = (y ∂y s)/sqrt(y+ε),
and C is the singular correction. No derivative in x or time is involved. -/
theorem entropy_sources_split (N U W C ρ q : ℝ) :
    (N/q+ρ*C)^2+(U-W-C)^2 ≤
      2*(N/q)^2+3*U^2+3*W^2+(2*ρ^2+3)*C^2 := by
  nlinarith only [sq_nonneg (N/q-ρ*C), sq_nonneg (U+W),
    sq_nonneg (U+C), sq_nonneg (W-C)]

end
end LSV.PositiveFactor.Scaffold
