/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.EntropyPointwise
import LSV.PositiveFactor.Scaffold.PeriodicEntropyBridge

/-! split at y=1 BEFORE integrating the drift-source envelope.
This prevents a spurious singular mixed moment of order two. -/
open MeasureTheory
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section

/-- P may be y^(1+2*lambda) (or a larger positive-power envelope).
For the drift bound in P1/P2 take F=C_mu/sMinus*(1+y)^(1+lambda).
The two hypotheses are precisely the elementary bounds on its square
in the regions y<=1 and y>=1. -/
theorem positive_principal_split (y ε F C P : ℝ)
    (hy : 0 < y) (he : 0 ≤ ε) (he1 : ε ≤ 1) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hsmall : y ≤ 1 → F^2 ≤ C)
    (hlarge : 1 ≤ y → F^2 ≤ C*y*P) :
    F^2*(1/y+ε/y^2) ≤ C*(1/y+ε/y^2+2*P) := by
  have hw : 0 ≤ 1/y+ε/y^2 := by positivity
  by_cases h : y ≤ 1
  · calc
      _ ≤ C*(1/y+ε/y^2) := mul_le_mul_of_nonneg_right (hsmall h) hw
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC
  · have hy1 : 1 ≤ y := le_of_lt (lt_of_not_ge h)
    have heY : ε/y ≤ 1 := (div_le_iff₀ hy).2 (by linarith)
    have hmul : C*y*P*(1/y+ε/y^2) = C*P*(1+ε/y) := by
      field_simp [hy.ne'] <;> ring
    calc
      _ ≤ C*y*P*(1/y+ε/y^2) := mul_le_mul_of_nonneg_right (hlarge hy1) hw
      _ = C*P*(1+ε/y) := hmul
      _ ≤ C*P*2 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC hP)
      _ = C*(2*P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC

/-- For N and Sy take G bounded by a constant times 1+y^d.
P may be y^(2*d); unlike the principal drift this term has no defect. -/
theorem positive_derivative_split (y G C P : ℝ)
    (hy : 0 < y) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hsmall : y ≤ 1 → G^2 ≤ C)
    (hlarge : 1 ≤ y → G^2 ≤ C*P) : G^2/y ≤ C*(1/y+P) := by
  by_cases h : y ≤ 1
  · calc
      _ ≤ C/y := div_le_div_of_nonneg_right (hsmall h) hy.le
      _ = C*(1/y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC
  · have hy1 : 1 ≤ y := le_of_lt (lt_of_not_ge h)
    calc
      _ ≤ C*P/y := div_le_div_of_nonneg_right (hlarge hy1) hy.le
      _ ≤ C*P/1 := div_le_div_of_nonneg_left (mul_nonneg hC hP) zero_lt_one hy1
      _ = C*P := div_one _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [one_div_pos.mpr hy]) hC

/-- Integrating (14.24) on one occupation measure. D is the actual
ε_n Y^-2 field, not Y^-2. All integrability is with respect to the same
measure; this statement is also usable after multiplication by a density. -/
theorem positive_integrated_H_envelope {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) (H P₁ P₂ N D : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h₁ : Integrable P₁ m) (h₂ : Integrable P₂ m)
    (hN : Integrable N m) (hD : Integrable D m)
    (hc : Integrable (fun _ : Ω => (1:ℝ)) m)
    (hHm : AEStronglyMeasurable H m) (hH0 : ∀ᵐ w ∂m, 0 ≤ H w)
    (hbound : ∀ᵐ w ∂m, H w ≤ C*(1+P₁ w+P₂ w+N w+D w)) :
    Integrable H m ∧ (∫ w, H w ∂m) ≤ C*((∫ _ : Ω, (1:ℝ) ∂m)+
      (∫ w, P₁ w ∂m)+(∫ w, P₂ w ∂m)+(∫ w, N w ∂m)+(∫ w, D w ∂m)) := by
  have hsum : Integrable (fun w => 1+P₁ w+P₂ w+N w+D w) m :=
    (((hc.add h₁).add h₂).add hN).add hD
  have hdom := hsum.const_mul C
  have hi : Integrable H m := by
    apply hdom.mono' hHm
    filter_upwards [hH0,hbound] with w hw hb
    simpa only [Real.norm_eq_abs,abs_of_nonneg hw] using hb
  refine ⟨hi,?_⟩
  have hb := integral_mono_ae hi hdom hbound
  rw [integral_const_mul] at hb
  have he : (∫ w, 1 + P₁ w + P₂ w + N w + D w ∂m) =
      (∫ _ : Ω, (1 : ℝ) ∂m) + (∫ w, P₁ w ∂m) +
        (∫ w, P₂ w ∂m) + (∫ w, N w ∂m) + (∫ w, D w ∂m) := by
    calc
      _ = (∫ w, 1 + P₁ w + P₂ w + N w ∂m) + (∫ w, D w ∂m) :=
        integral_add (((hc.add h₁).add h₂).add hN) hD
      _ = ((∫ w, 1 + P₁ w + P₂ w ∂m) + (∫ w, N w ∂m)) + (∫ w, D w ∂m) := by
        congr 1
        exact integral_add ((hc.add h₁).add h₂) hN
      _ = (((∫ w, 1 + P₁ w ∂m) + (∫ w, P₂ w ∂m)) + (∫ w, N w ∂m)) +
          (∫ w, D w ∂m) := by
        congr 2
        exact integral_add (hc.add h₁) h₂
      _ = _ := by
        rw [show (∫ w, 1 + P₁ w ∂m) = (∫ _ : Ω, (1 : ℝ) ∂m) + (∫ w, P₁ w ∂m) from
          integral_add hc h₁]
  rw [he] at hb
  exact hb

end
end LSV.PositiveFactor.Scaffold
