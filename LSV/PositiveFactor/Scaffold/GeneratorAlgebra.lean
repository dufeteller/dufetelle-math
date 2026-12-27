/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.MomentAlgebra
import LSV.Heston.CIR.LaplaceEvolution

/-! Pointwise algebra for the positive-factor branch, book v0.21 §14.2.1.
No law, solution, derivative of the drift or time regularity is assumed here.
The auxiliary comparison parameters do not define the actual factor. -/

set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section

/-- Logarithmic variance, including ε = 0 for the target. -/
def logVariance (s ε y : ℝ) : ℝ := s^2 / (y+ε)

def logDrift (μ s ε y : ℝ) : ℝ := μ/y - logVariance s ε y / 2

def physicalVariance (s ε y : ℝ) : ℝ := s^2*y^2/(y+ε)

theorem factor_chain (μ s ε y u v : ℝ) (hy : 0 < y) (he : 0 ≤ ε) :
    logDrift μ s ε y * (y*u) + logVariance s ε y/2*(y*u+y^2*v) =
      μ*u + physicalVariance s ε y/2*v := by
  unfold logDrift logVariance physicalVariance
  field_simp [hy.ne', (show 0 < y+ε by linarith).ne'] <;> ring

theorem physical_variance_le (s S ε y : ℝ) (hy : 0 < y) (he : 0 ≤ ε)
    (hs : 0 ≤ s) (hS : s ≤ S) :
    physicalVariance s ε y ≤ S^2*y := by
  have hS0 : 0 ≤ S := hs.trans hS
  have hsq : s^2 ≤ S^2 := (sq_le_sq₀ hs hS0).2 hS
  unfold physicalVariance
  apply (div_le_iff₀ (show 0 < y+ε by linarith)).2
  nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg y),
    mul_nonneg (sq_nonneg S) (mul_nonneg hy.le he)]

/-- Comparison with the auxiliary CIR generator, for decreasing convex tests. -/
theorem generator_comparison (μ s S A B ε y u v : ℝ)
    (hy : 0 < y) (he : 0 ≤ ε) (hs : 0 ≤ s) (hS : s ≤ S)
    (hμ : A-B*y ≤ μ) (hu : u ≤ 0) (hv : 0 ≤ v) :
    μ*u + physicalVariance s ε y/2*v ≤ (A-B*y)*u + S^2*y/2*v := by
  have h₁ := mul_le_mul_of_nonpos_right hμ hu
  have h₂ := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (physical_variance_le s S ε y hy he hs hS)
      (by norm_num : (0:ℝ) ≤ 2)) hv
  exact add_le_add h₁ h₂

/-- B = 0 causes no singularity in the reuse of the existing CIR transform:
use the weaker lower envelope A - (B+1)y, without changing ν. -/
theorem comparison_parameters (A B S y μ : ℝ)
    (hA : 0 < A) (hB : 0 ≤ B) (hS : 0 < S) (hy : 0 < y)
    (hμ : A-B*y ≤ μ) :
    0 < B+1 ∧ 0 < A/(B+1) ∧
    (B+1)*(A/(B+1)-y) ≤ μ ∧
    (2*A/S^2)*S^2/2 = (B+1)*(A/(B+1)) := by
  have hk : 0 < B+1 := by linarith
  have hcancel : (B+1)*(A/(B+1)) = A := by
    field_simp [hk.ne']
  refine ⟨hk, div_pos hA hk, ?_, ?_⟩
  · rw [mul_sub, hcancel]
    nlinarith only [hμ,hy]
  · rw [hcancel]
    field_simp [hS.ne'] <;> ring

/-- Apply the exact CIR transform at the auxiliary parameters, not a CIR law. -/
theorem laplace_test_comparison (μ s S A B ε y freq t : ℝ)
    (hA : 0 < A) (hB : 0 ≤ B) (hS : 0 < S) (hy : 0 < y)
    (he : 0 ≤ ε) (hs : 0 ≤ s) (hsS : s ≤ S)
    (hμ : A-B*y ≤ μ) (hf : 0 ≤ freq) (ht : 0 ≤ t) :
    let κ := B+1
    let θ := A/κ
    let ν := 2*A/S^2
    let D := LSV.HestonPreparation.cirD κ S freq t
    let F := LSV.HestonPreparation.cirPhi κ S ν freq t y
    μ*(-D*F) + physicalVariance s ε y/2*(D^2*F) ≤
      κ*(θ-y)*(-D*F) + S^2*y/2*(D^2*F) := by
  intro κ θ ν D F
  obtain ⟨hk, _, hμ', _⟩ := comparison_parameters A B S y μ hA hB hS hy hμ
  have hq := LSV.HestonPreparation.cirQ_positive (B+1) S freq t hk hf ht
  have hD : 0 ≤ D := by
    dsimp [D,κ,LSV.HestonPreparation.cirD,LSV.HestonPreparation.cirN]
    exact div_nonneg (mul_nonneg hf (Real.exp_pos _).le) hq.le
  have hF : 0 ≤ F := LSV.HestonPreparation.cirPhi_nonnegative _ _ _ _ _ _
  have h₁ := mul_le_mul_of_nonpos_right hμ' (show -D*F ≤ 0 from
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD) hF)
  have h₂ := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (physical_variance_le s S ε y hy he hs hsS)
      (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg (sq_nonneg D) hF)
  exact add_le_add h₁ h₂

theorem variance_defect (s ε y : ℝ) (hy : 0 < y) (he : 0 < ε) :
    logVariance s 0 y - logVariance s ε y = s^2*ε/(y*(y+ε)) := by
  unfold logVariance
  rw [add_zero]
  field_simp [hy.ne', (add_pos hy he).ne'] <;> ring

theorem inverse_defect_identity (μ s ε y : ℝ) (hy : 0 < y) (he : 0 < ε) :
    μ*(-ε/y^2) + physicalVariance s ε y/2*(2*ε/y^3) =
      -μ*ε/y^2+s^2*(ε/(y*(y+ε))) := by
  unfold physicalVariance
  field_simp [hy.ne', (add_pos hy he).ne'] <;> ring

/-- Book (14.11): pointwise drift estimate before integrating the evolution.
Only inverse orders 1 and 1+α occur on the right. -/
theorem inverse_defect_generator_le (μ s S A B ε y α : ℝ)
    (hy : 0 < y) (he : 0 < ε) (hs : 0 ≤ s) (hsS : s ≤ S)
    (hμ : A-B*y ≤ μ) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    μ*(-ε/y^2) + physicalVariance s ε y/2*(2*ε/y^3) ≤
      -A*(ε/y^2) + B*(ε/y) + S^2*((ε/y)^α/y) := by
  have hsq : s^2 ≤ S^2 := (sq_le_sq₀ hs (hs.trans hsS)).2 hsS
  have h₁ := mul_le_mul_of_nonpos_right hμ (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (sq_nonneg y))
  have h₁' : -μ*ε/y^2 ≤ -A*(ε/y^2)+B*(ε/y) := by
    calc
      _ = μ*(-ε/y^2) := by ring
      _ ≤ (A-B*y)*(-ε/y^2) := h₁
      _ = _ := by field_simp [hy.ne'] <;> ring
  have h₂ := mul_le_mul_of_nonneg_right hsq
    (show 0 ≤ ε/(y*(y+ε)) by positivity)
  have h₃ := mul_le_mul_of_nonneg_left
    (LSV.HestonPreparation.regularization_defect_power_bound ε y α hy he hα hα1)
    (sq_nonneg S)
  rw [inverse_defect_identity μ s ε y hy he]
  exact add_le_add h₁' (h₂.trans h₃)

/-- Rewrite the interpolation envelope as ε^α y^(-1-α). -/
theorem defect_envelope_power (ε y α : ℝ) (hy : 0 < y) (he : 0 < ε) :
    (ε/y)^α/y = ε^α * y^(-1-α) := by
  rw [Real.div_rpow he.le hy.le]
  have hpow : y ^ (-1-α) = (y^α*y)⁻¹ := by
    calc
      _ = y ^ (-(α+1)) := by congr 1 <;> ring
      _ = (y ^ (α+1))⁻¹ := by rw [Real.rpow_neg hy.le]
      _ = (y^α*y)⁻¹ := by rw [Real.rpow_add hy, Real.rpow_one]
  rw [hpow]
  have hya : 0 < y^α := Real.rpow_pos_of_pos hy _
  field_simp [hy.ne', hya.ne'] <;> ring

end
end LSV.PositiveFactor.Scaffold
