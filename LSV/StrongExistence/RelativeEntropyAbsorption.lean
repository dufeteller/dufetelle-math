/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Entropy

/-! Absorption of the four relative-entropy terms in (15.33). -/

open MeasureTheory

namespace LSV

/-- At each price fibre, apply Young using the same scalar marginal,
the same centered variance, and the sharp conditional Pinsker bound.
The price energy retained on the left has coefficient `α/4`. -/
theorem relative_entropy_fibre_absorption {a a₀ α C q B ζ V K : ℝ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hα : 0 < α) (hq : 0 ≤ q)
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hp : ζ^2 ≤ 2*K) :
    C*q*(B*ζ*Real.sqrt V+B^2*ζ^2) ≤
      α/4*(a*q*V)+2*(C+C^2/(α*a₀))*q*B^2*K := by
  let c := α*a₀
  let X := Real.sqrt V
  let Y := C*B*ζ
  have hc : 0 < c := mul_pos hα ha₀
  have hX : X^2 = V := Real.sq_sqrt hV
  have hY : X*Y ≤ c/4*V+Y^2/c := by
    have hh := sq_nonneg (c*X-2*Y)
    have h := mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr (show 0 ≤ 4*c by positivity))
    have he : (c*X-2*Y)^2*(4*c)⁻¹ = c/4*V+Y^2/c-X*Y := by
      rw [← hX]
      field_simp [hc.ne']
      ring
    rw [zero_mul,he] at h
    linarith
  have h2 := mul_le_mul_of_nonneg_right ha (mul_nonneg
    (div_nonneg hα.le (by norm_num : (0:ℝ) ≤ 4)) (mul_nonneg hq hV))
  have hk := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (add_nonneg hC (div_nonneg (sq_nonneg C) hc.le)) (mul_nonneg hq (sq_nonneg B)))
  calc
    _ = q*(X*Y)+C*q*B^2*ζ^2 := by dsimp only [X,Y]; ring
    _ ≤ q*(c/4*V+Y^2/c)+C*q*B^2*ζ^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hY hq) le_rfl
    _ = a₀*(α/4*(q*V))+((C+C^2/c)*(q*B^2))*ζ^2 := by
      dsimp only [Y,c]
      ring
    _ ≤ _ := by
      dsimp only [c] at hk
      linarith only [h2,hk]

/-- Combine the four absolute remainder bounds in (15.30). The scalar
bound (D) controls the fixed coefficient ratios and the coefficient
relating the two conditional laws. The factor mixed integral uses its
post-cancellation bound. -/
theorem relative_fibre_four_remainders_bound
    (a q D B ζ V e h δ δr I₂ I₃ I₄ : ℝ)
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hD : 1 ≤ D) (haD : a ≤ D)
    (hB : 0 ≤ B) (hζ : 0 ≤ ζ)
    (he : |e| ≤ D*(B*ζ))
    (hh : |h| ≤ B*ζ+D*Real.sqrt V)
    (hδ : |δ| ≤ D*ζ) (hδr : |δr| ≤ D*ζ)
    (h₂ : |I₂| ≤ D*B*(B*ζ+(1+D)*Real.sqrt V))
    (h₃ : |I₃| ≤ D*(B*ζ))
    (h₄ : |I₄| ≤ B*(B*ζ+2*D*Real.sqrt V)) :
    let C := (D^2/2+D^3/2+D)*(1+D)+D*(1+2*D)
    |a*q*e*h/2| + |-a*q*δ*I₂/2| + |-q*h*I₃| + |-q*δr*I₄| ≤
      C*q*(B*ζ*Real.sqrt V+B^2*ζ^2) := by
  intro C
  let u := B*ζ
  let s := Real.sqrt V
  have hu : 0 ≤ u := mul_nonneg hB hζ
  have hs : 0 ≤ s := Real.sqrt_nonneg V
  have hD₀ : 0 ≤ D := by linarith only [hD]
  have hh' : |h| ≤ (1+D)*(u+s) :=
    hh.trans (by nlinarith only [mul_nonneg hD₀ hu,hs])
  have h₂' : |I₂| ≤ D*B*((1+D)*(u+s)) :=
    h₂.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_nonneg hD₀ hu]) (mul_nonneg hD₀ hB))
  have h₄' : |I₄| ≤ B*((1+2*D)*(u+s)) :=
    h₄.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_nonneg hD₀ hu,hs]) hB)
  have r₁ : |a*q*e*h/2| ≤ D*q*(D*u)*((1+D)*(u+s))/2 := by
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hq,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    gcongr
  have r₂ : |-a*q*δ*I₂/2| ≤ D*q*(D*ζ)*(D*B*((1+D)*(u+s)))/2 := by
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg ha,abs_of_nonneg hq,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    gcongr
  have r₃ : |-q*h*I₃| ≤ q*((1+D)*(u+s))*(D*u) := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hq]
    gcongr
  have r₄ : |-q*δr*I₄| ≤ q*(D*ζ)*(B*((1+2*D)*(u+s))) := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hq]
    gcongr
  refine (add_le_add (add_le_add (add_le_add r₁ r₂) r₃) r₄).trans_eq ?_
  dsimp only [C,u,s]
  ring

/-- Add the fibre source estimate to the integrated elliptic coercivity of
the full quadratic form. This gives the constants in (15.33), while
retaining the complete factor dissipation coefficient. -/
theorem relative_entropy_integrated_absorption {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a q V K R : X → ℝ) (α a₀ C B Qx Qy Q : ℝ)
    (hα : 0 < α) (ha₀ : 0 < a₀) (hC : 0 ≤ C)
    (hQ : α*(Qx+Qy) ≤ Q)
    (hx : (∫ x, a x*q x*V x ∂μ)=Qx)
    (hi : Integrable (fun x => a x*q x*V x) μ)
    (hk : Integrable (fun x => q x*K x) μ) (hr : Integrable R μ)
    (h : ∀ᵐ x ∂μ, ∃ ζ : ℝ, a₀ ≤ a x ∧ 0 ≤ q x ∧ 0 ≤ V x ∧
        ζ^2 ≤ 2*K x ∧ R x ≤ C*q x*(B*ζ*Real.sqrt (V x)+B^2*ζ^2)) :
    -(1/2:ℝ)*Q+(∫ x, R x ∂μ)+α/4*Qx+α/2*Qy ≤
      2*(C+C^2/(α*a₀))*B^2*(∫ x, q x*K x ∂μ) := by
  let E := 2*(C+C^2/(α*a₀))*B^2
  have he : ∀ᵐ x ∂μ, R x ≤ α/4*(a x*q x*V x)+E*(q x*K x) := by
    filter_upwards [h] with x hx
    obtain ⟨ζ,ha,hq,hV,hp,hR⟩ := hx
    have hh := relative_entropy_fibre_absorption (B := B) ha₀ ha hα hq hC hV hp
    exact hR.trans (hh.trans_eq (by dsimp only [E]; ring))
  have hh := integral_mono_ae hr ((hi.const_mul (α/4)).add (hk.const_mul E)) he
  simp only [Pi.add_apply] at hh
  rw [integral_add (hi.const_mul (α/4)) (hk.const_mul E),integral_const_mul,integral_const_mul,hx] at hh
  change _ ≤ E*(∫ x, q x*K x ∂μ)
  nlinarith only [hQ,hh]

end LSV
