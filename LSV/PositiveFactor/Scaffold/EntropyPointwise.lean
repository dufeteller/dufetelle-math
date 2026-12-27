/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.DefectBudget
import LSV.PositiveFactor.Scaffold.RegularizedPointwise

/-! Book (14.23)–(14.24): pointwise algebra. The directional weak
chain rule is a separate obligation in the coefficient-construction block.
All derivative arguments are VALUES of the log-coordinate derivatives. -/
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section

/-- Use q²=y+ε, eta=s/q and the actual derivative etaY. -/
theorem positive_entropy_source_identity (μ s ρ Sy Ry ellY y ε q : ℝ)
    (hy : 0 < y) (hs : 0 < s) (hq : 0 < q) (hq2 : q^2=y+ε) :
    let eta := s/q
    let etaY := Sy/q-s*y/(2*q^3)
    let b := μ/y-eta^2/2
    let N := ρ*Sy+s*Ry+ρ*s*(ellY-1)/2
    let C := s*ε/(2*q^3)
    ρ*etaY+eta*Ry+ρ*eta/2*ellY = N/q+ρ*C ∧
      b/eta-etaY = μ*q/(s*y)-Sy/q-C := by
  dsimp only
  have he : ε=q^2-y := by linarith
  rw [he]
  constructor <;> field_simp [hy.ne',hs.ne',hq.ne'] <;> ring

/-- Uniform numerator estimates, after the weak derivatives have been
identified. W is L(1+y^d); no derivatives of rho in x are used. -/
theorem positive_entropy_numerator_bound (ρ s Sy Ry ellY R S W : ℝ)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (hr : |ρ| ≤ R) (hs : |s| ≤ S) (hSy : |Sy| ≤ W)
    (hRy : |Ry| ≤ W) (hL : |ellY| ≤ W) :
    |ρ*Sy+s*Ry+ρ*s*(ellY-1)/2| ≤ (R+S)*W+R*S*(W+1)/2 := by
  have h₁ : |ρ*Sy| ≤ R*W := by
    rw [abs_mul]
    exact mul_le_mul hr hSy (abs_nonneg _) hR
  have h₂ : |s*Ry| ≤ S*W := by
    rw [abs_mul]
    exact mul_le_mul hs hRy (abs_nonneg _) hS
  have h₃ : |ellY-1| ≤ W+1 := by
    calc
      _ ≤ |ellY|+|(1 : ℝ)| := abs_sub _ _
      _ ≤ W+1 := by simpa using add_le_add_right hL 1
  have h₄ : |ρ*s*(ellY-1)/2| ≤ R*S*(W+1)/2 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul hr hs (abs_nonneg _) hR) h₃
        (abs_nonneg _) (mul_nonneg hR hS)) (by norm_num)
  calc
    _ ≤ |ρ*Sy+s*Ry|+|ρ*s*(ellY-1)/2| := abs_add_le _ _
    _ ≤ (|ρ*Sy|+|s*Ry|)+|ρ*s*(ellY-1)/2| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by linarith only [h₁,h₂,h₄]

/-- Exact principal-square envelope with a supplied bound on |mu/s|.
F will be C_mu/sMinus*(1+y)^(1+lambda). -/
theorem positive_entropy_principal_square (μ s q y ε F : ℝ)
    (hy : 0 < y) (hs : 0 < s) (he : 0 ≤ ε) (hq2 : q^2=y+ε)
    (hF : 0 ≤ F) (hbound : |μ/s| ≤ F) :
    (μ*q/(s*y))^2 ≤ F^2*(1/y+ε/y^2) := by
  have hb : (μ/s)^2 ≤ F^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg (μ/s)) hF).2 hbound
    simpa only [sq_abs] using hh
  have hscale : 0 ≤ q^2/y^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ = (μ/s)^2*(q^2/y^2) := by field_simp [hs.ne',hy.ne'] <;> ring
    _ ≤ F^2*(q^2/y^2) := mul_le_mul_of_nonneg_right hb hscale
    _ = _ := by rw [hq2]; field_simp [hy.ne'] <;> ring

/-- Fully separated source estimate. The single epsilon/y² defect is
kept explicitly. P2–P4 give envelopes for N, Sy and mu/s. -/
theorem positive_entropy_H_envelope (μ s ρ N Sy y ε q F G W R S : ℝ)
    (hy : 0 < y) (hs : 0 < s) (hq : 0 < q) (he : 0 ≤ ε)
    (hq2 : q^2=y+ε) (hF : 0 ≤ F) (hG : 0 ≤ G) (hW : 0 ≤ W)
    (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hμ : |μ/s| ≤ F) (hN : |N| ≤ G) (hSy : |Sy| ≤ W)
    (hρ : |ρ| ≤ R) (hσ : s ≤ S) :
    let C := s*ε/(2*q^3)
    (N/q+ρ*C)^2+(μ*q/(s*y)-Sy/q-C)^2 ≤
      2*G^2/y+3*F^2*(1/y+ε/y^2)+3*W^2/y+(2*R^2+3)*(S^2/(4*y)) := by
  intro C
  have hmain := positive_entropy_principal_square μ s q y ε F hy hs he hq2 hF hμ
  have hcorr := entropy_correction_square s y ε q hy he hq hq2
  change C^2 ≤ _ at hcorr
  have hρ2 : ρ^2 ≤ R^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ρ) hR).2 hρ
  have hs2 : s^2 ≤ S^2 := (sq_le_sq₀ hs.le hS).2 hσ
  have hN2 : N^2 ≤ G^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg N) hG).2 hN
  have hSy2 : Sy^2 ≤ W^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg Sy) hW).2 hSy
  have hNq : (N/q)^2 ≤ G^2/y := by
    rw [div_pow,hq2]
    exact (div_le_div_of_nonneg_right hN2 (add_nonneg hy.le he)).trans
      (div_le_div_of_nonneg_left (sq_nonneg G) hy (le_add_of_nonneg_right he))
  have hSyq : (Sy/q)^2 ≤ W^2/y := by
    rw [div_pow,hq2]
    exact (div_le_div_of_nonneg_right hSy2 (add_nonneg hy.le he)).trans
      (div_le_div_of_nonneg_left (sq_nonneg W) hy (le_add_of_nonneg_right he))
  have hC : C^2 ≤ S^2/(4*y) := hcorr.trans
    (div_le_div_of_nonneg_right hs2 (by positivity))
  have hRC := mul_le_mul (show 2*ρ^2+3 ≤ 2*R^2+3 by linarith)
    hC (sq_nonneg C) (by positivity : 0 ≤ 2*R^2+3)
  have hsplit := entropy_sources_split N (μ*q/(s*y)) (Sy/q) C ρ q
  refine hsplit.trans ?_
  have hNq' := mul_le_mul_of_nonneg_left hNq (show 0 ≤ (2 : ℝ) by norm_num)
  have hmain' := mul_le_mul_of_nonneg_left hmain (show 0 ≤ (3 : ℝ) by norm_num)
  have hSyq' := mul_le_mul_of_nonneg_left hSyq (show 0 ≤ (3 : ℝ) by norm_num)
  simpa only [mul_div_assoc, mul_assoc] using
    add_le_add (add_le_add (add_le_add hNq' hmain') hSyq') hRC

end
end LSV.PositiveFactor.Scaffold
