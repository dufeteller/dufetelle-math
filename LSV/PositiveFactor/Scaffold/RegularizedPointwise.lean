/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.MomentEvolution

/-! Pointwise algebra for the real coefficients under P1/P2. No smoothness
of the drift or of the time variable is used. -/
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

/-- Auxiliary CIR parameters for the comparison test only. Choosing B+1
handles B=0 without changing the critical inverse-moment exponent. -/
def auxiliaryCIR (A B S : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hS : 0 < S)
    (hν : S^2 < 2*A) : CIRParameters where
  kappa := B+1
  theta := A/(B+1)
  xi := S
  rho := 0
  kappa_pos := by linarith
  theta_pos := div_pos hA (by linarith)
  xi_pos := hS
  rho_bound := by norm_num
  feller := by
    have hk : B+1 ≠ 0 := by linarith
    have he : 2*(B+1)*(A/(B+1)) = 2*A := by field_simp [hk]
    rw [he]
    exact hν

theorem auxiliaryCIR_nu (A B S : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hS : 0 < S)
    (hν : S^2 < 2*A) : (auxiliaryCIR A B S hA hB hS hν).nu = 2*A/S^2 := by
  change 2*(B+1)*(A/(B+1))/S^2 = _
  have hk : B+1 ≠ 0 := by linarith
  field_simp [hk,hS.ne'] <;> ring

/-- The factor eta is s(t,y)/sqrt(y+eps); these helpers are pointwise. -/
def positiveLogEta (s ε y : ℝ) : ℝ := s / Real.sqrt (y+ε)

def positiveLogDrift (μ s ε y : ℝ) : ℝ := μ/y - positiveLogEta s ε y ^ 2/2

theorem positiveLogEta_sq (s ε y : ℝ) (hy : 0 < y) (he : 0 ≤ ε) :
    positiveLogEta s ε y ^ 2 = s^2/(y+ε) := by
  rw [positiveLogEta,div_pow,Real.sq_sqrt (add_nonneg hy.le he)]

theorem positiveLogEta_bounds (s S ε y : ℝ) (hy : 0 < y) (he : 0 < ε)
    (hs : 0 < s) (hS : s ≤ S) :
    0 < positiveLogEta s ε y ∧ positiveLogEta s ε y ≤ S/Real.sqrt ε := by
  unfold positiveLogEta
  exact ⟨div_pos hs (Real.sqrt_pos.mpr (add_pos hy he)),
    (div_le_div_of_nonneg_right hS (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (hs.le.trans hS) (Real.sqrt_pos.mpr he)
        (Real.sqrt_le_sqrt (by linarith)))⟩

theorem positiveLogEta_sq_upper (s S ε y : ℝ) (hy : 0 < y) (he : 0 ≤ ε)
    (hs : 0 ≤ s) (hS : s ≤ S) : positiveLogEta s ε y ^ 2 ≤ S^2/y := by
  rw [positiveLogEta_sq s ε y hy he]
  have hsq : s^2 ≤ S^2 := (sq_le_sq₀ hs (hs.trans hS)).2 hS
  exact (div_le_div_of_nonneg_right hsq (add_nonneg hy.le he)).trans
    (div_le_div_of_nonneg_left (sq_nonneg S) hy (le_add_of_nonneg_right he))

theorem positiveLogDrift_lower (μ s S A B ε y : ℝ) (hy : 0 < y) (he : 0 ≤ ε)
    (hs : 0 ≤ s) (hS : s ≤ S) (hν : S^2/2 ≤ A) (hμ : A-B*y ≤ μ) :
    -B ≤ positiveLogDrift μ s ε y := by
  have h₁ := div_le_div_of_nonneg_right hμ hy.le
  have h₂ := positiveLogEta_sq_upper s S ε y hy he hs hS
  have h₃ := div_le_div_of_nonneg_right hν hy.le
  have h₄ : (A-B*y)/y = A/y-B := by field_simp [hy.ne'] <;> ring
  have h₅ : S^2/y/2 = (S^2/2)/y := by ring
  rw [h₄] at h₁
  unfold positiveLogDrift
  linarith only [h₁,h₂,h₃,h₅]

/-- Fixed-index exponential envelope, in fact with constants independent of ε. -/
theorem positiveLogDrift_abs (μ s S C ε z : ℝ) (he : 0 ≤ ε)
    (hs : 0 ≤ s) (hS : s ≤ S) (hC : 0 ≤ C)
    (hμ : |μ| ≤ C*(1+Real.exp z)) :
    |positiveLogDrift μ s ε (Real.exp z)| ≤ C+(C+S^2/2)*Real.exp (-z) := by
  let y := Real.exp z
  have hy : 0 < y := Real.exp_pos _
  have h₁ : |μ/y| ≤ C*(1+y)/y := by
    rw [abs_div,abs_of_pos hy]
    exact div_le_div_of_nonneg_right hμ hy.le
  have h₂ := positiveLogEta_sq_upper s S ε y hy he hs hS
  have h₃ : C*(1+y)/y = C+C/y := by field_simp [hy.ne'] <;> ring
  rw [h₃] at h₁
  have h₄ : Real.exp (-z) = 1/y := by simp [y,Real.exp_neg,one_div]
  change |μ/y-positiveLogEta s ε y^2/2| ≤ _
  rw [h₄]
  calc
    _ ≤ |μ/y| + |positiveLogEta s ε y^2/2| := abs_sub _ _
    _ ≤ C+C/y + S^2/y/2 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ positiveLogEta s ε y^2/2)]
      exact add_le_add h₁ (div_le_div_of_nonneg_right h₂ (by norm_num))
    _ = _ := by ring

/-- Uniform one-sided logarithmic drift, including B=0. -/
theorem positiveLogDrift_one_sided (μ s S A B C ε z : ℝ)
    (he : 0 ≤ ε) (hs : 0 ≤ s) (hS : s ≤ S) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hν : S^2/2 ≤ A) (hlow : A-B*Real.exp z ≤ μ)
    (hup : |μ| ≤ C*(1+Real.exp z)) :
    z*positiveLogDrift μ s ε (Real.exp z) ≤ max B (2*C)*(1+z^2) := by
  have hmax : 0 ≤ max B (2*C) := hB.trans (le_max_left _ _)
  have hzabs : |z| ≤ 1+z^2 := by
    nlinarith only [sq_nonneg (|z|-1/2),sq_abs z]
  have hy : 0 < Real.exp z := Real.exp_pos _
  by_cases hz : 0 ≤ z
  · have hy1 : 1 ≤ Real.exp z := Real.one_le_exp_iff.mpr hz
    have hdiv : μ/Real.exp z ≤ 2*C := by
      apply (div_le_iff₀ hy).2
      have hm := (le_abs_self μ).trans hup
      nlinarith only [hm,mul_nonneg hC (sub_nonneg.mpr hy1)]
    have hb : positiveLogDrift μ s ε (Real.exp z) ≤ 2*C := by
      unfold positiveLogDrift
      linarith only [hdiv,sq_nonneg (positiveLogEta s ε (Real.exp z))]
    calc
      _ ≤ z*(2*C) := mul_le_mul_of_nonneg_left hb hz
      _ = (2*C)*|z| := by rw [abs_of_nonneg hz]; ring
      _ ≤ max B (2*C)*|z| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hzabs hmax
  · have hz' : z ≤ 0 := le_of_not_ge hz
    have hb := positiveLogDrift_lower μ s S A B ε (Real.exp z) hy he hs hS hν hlow
    calc
      _ ≤ z*(-B) := mul_le_mul_of_nonpos_left hb hz'
      _ = B*|z| := by rw [abs_of_nonpos hz']; ring
      _ ≤ max B (2*C)*|z| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hzabs hmax

/-- The two inequalities needed by curve_laplace_comparison. -/
theorem regularized_factor_comparison (A B S μ s ε z : ℝ)
    (hB : 0 ≤ B) (he : 0 ≤ ε) (hs : 0 ≤ s) (hS : s ≤ S)
    (hμ : A-B*Real.exp z ≤ μ) :
    (B+1)*(A/(B+1)-Real.exp z) ≤
      Real.exp z*(positiveLogDrift μ s ε (Real.exp z)+positiveLogEta s ε (Real.exp z)^2/2) ∧
    (Real.exp z)^2*positiveLogEta s ε (Real.exp z)^2 ≤ S^2*Real.exp z := by
  let y := Real.exp z
  have hy : 0 < y := Real.exp_pos _
  have hk : B+1 ≠ 0 := by linarith
  have hleft : (B+1)*(A/(B+1)-y) = A-(B+1)*y := by field_simp [hk] <;> ring
  have hright : y*(positiveLogDrift μ s ε y+positiveLogEta s ε y^2/2) = μ := by
    unfold positiveLogDrift
    field_simp [hy.ne'] <;> ring
  change (B+1)*(A/(B+1)-y) ≤ _ ∧ y^2*positiveLogEta s ε y^2 ≤ S^2*y
  refine ⟨?_,?_⟩
  · rw [hleft,hright]
    nlinarith only [hμ,hy]
  · calc
      _ ≤ y^2*(S^2/y) := mul_le_mul_of_nonneg_left
        (positiveLogEta_sq_upper s S ε y hy he hs hS) (sq_nonneg y)
      _ = _ := by field_simp [hy.ne'] <;> ring

/-- The source estimate needed by family_positive_moment for each m≥2. -/
theorem positive_power_generator_bound (μ s S C ε z m : ℝ)
    (he : 0 ≤ ε) (hs : 0 ≤ s) (hS : s ≤ S) (hC : 0 ≤ C)
    (hm : 2 ≤ m) (hμ : |μ| ≤ C*(1+Real.exp z)) :
    (positiveLogDrift μ s ε (Real.exp z)*m + positiveLogEta s ε (Real.exp z)^2/2*m^2)*Real.exp (m*z) ≤
      (2*m*C + S^2*(m^2-m)/2)*(1+Real.exp (m*z)) := by
  let y := Real.exp z
  let E := Real.exp (m*z)
  let L := Real.exp ((m-1)*z)
  let V := positiveLogEta s ε y^2
  have hy : 0 < y := Real.exp_pos _
  have hE : 0 < E := Real.exp_pos _
  have hm0 : 0 ≤ m := by linarith
  have hm2 : 0 ≤ m^2-m := by nlinarith only [mul_nonneg hm0 (show 0 ≤ m-1 by linarith)]
  have hEL : E/y = L := by
    dsimp [E,y,L]
    rw [← Real.exp_sub]
    congr 1
    ring
  have hVE : V*E ≤ S^2*L := by
    calc
      _ ≤ (S^2/y)*E := mul_le_mul_of_nonneg_right
        (positiveLogEta_sq_upper s S ε y hy he hs hS) hE.le
      _ = _ := by rw [show S^2/y*E = S^2*(E/y) by ring,hEL]
  have hL : L ≤ 1+E := by
    by_cases hz : 0 ≤ z
    · have hle : L ≤ E := Real.exp_le_exp.mpr (by nlinarith only [hz])
      linarith
    · have hle : L ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge hz))
      linarith
  have hμ' : μ ≤ C*(1+y) := (le_abs_self μ).trans hμ
  have hd : m*μ*L ≤ m*C*(L+E) := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ' hm0)
      (Real.exp_pos ((m-1)*z)).le
    have hyL : y*L = E := by rw [← hEL]; field_simp [hy.ne']
    calc
      _ ≤ m*(C*(1+y))*L := hmul
      _ = _ := by rw [show m*(C*(1+y))*L = m*C*(L+y*L) by ring,hyL]
  change (positiveLogDrift μ s ε y*m+V/2*m^2)*E ≤ _
  unfold positiveLogDrift
  change ( (μ/y-V/2)*m+V/2*m^2)*E ≤ _
  calc
    _ = m*μ*L+(m^2-m)/2*(V*E) := by rw [← hEL]; ring
    _ ≤ m*C*(L+E)+(m^2-m)/2*(S^2*L) :=
      add_le_add hd (mul_le_mul_of_nonneg_left hVE (by positivity))
    _ ≤ _ := by
      have hsum : L+E ≤ 2*(1+E) := by linarith
      have h₁ := mul_le_mul_of_nonneg_left hsum (mul_nonneg hm0 hC)
      have h₂ := mul_le_mul_of_nonneg_left hL (mul_nonneg (by positivity : 0 ≤ (m^2-m)/2) (sq_nonneg S))
      nlinarith only [h₁,h₂]

end
end LSV.PositiveFactor.Scaffold
