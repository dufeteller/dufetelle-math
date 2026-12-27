/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PotentialCost

/-!
# Pointwise differential inequality with constants independent of the test family
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

theorem Parameters.factorConstant_pos (P : Parameters) : 0 < P.factorConstant := by
  have hn := P.positive
  have hk := P.hk
  unfold factorConstant
  positivity

namespace Market
variable (D : Market) (P : Parameters)

def entropyFactor := 2+D.T*P.factorConstant
def mixedCost := D.T^2*(2*P.σ^2*(P.ν+1)^2+P.factorConstant)

def growthCost (α ε : ℝ) :=
  let K := D.entropyFactor P
  let δ := ε/(K*D.T)
  K*D.T*(P.ν + tailMass P.ν + logCost P.ν α (δ/2) +
      logCost 1 α (δ/2/2^α) + 1) + K^2/(4*ε)

theorem entropyFactor_pos : 0 < D.entropyFactor P := by
  have := D.pos
  have := P.factorConstant_pos
  unfold entropyFactor
  positivity

theorem growthCost_pos (α : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < D.growthCost P α ε := by
  have hk := D.entropyFactor_pos P
  have ht := D.pos
  have hn := P.positive
  have hh := tailMass_nonneg P.ν
  unfold growthCost logCost
  dsimp only
  positivity

end Market

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (D : Market) (w : Inputs ι)
  (B : Barrier A.P A.U)

def adjustedRate (t a ρ J : ℝ) :=
  2*t*A.entropy w + t^2*A.adjusted w B a ρ J + A.vertical B w

def weightedLoss (α b t : ℝ) :=
  (A.slice w).total α b + t^2*A.dissipation w B

theorem weightedLoss_nonneg {α b : ℝ} (ha : α < A.P.ν) (hb : 0 < b) (t : ℝ) :
    0 ≤ A.weightedLoss w B α b t := by
  have h := (A.slice w).total_ge ((A.slice w).radial ha hb).1
  exact add_nonneg (zero_le_one.trans h) (mul_nonneg (sq_nonneg _) (A.dissipation_nonneg w B))

theorem weighted_budget (hp : B.Polynomial) (hw : A.U.mode = .weighted)
    {t a ρ α b C c ε : ℝ} (ht : t ∈ Ioc 0 D.T) (ha : D.H.lo ≤ a)
    (hr : |ρ| ≤ D.cap) (hα : 0 < α) (hν : α < A.P.ν) (hb : 0 < b)
    (hε : 0 < ε) (hc : 2*ε ≤ c) (hd : 2*ε ≤ D.coercivity A.P)
    (hv : ∀ y > 0, B.drift y ≤ C-c*Weighted.R α b y) (J : ℝ) :
    A.adjustedRate w B t a ρ J + ε*A.weightedLoss w B α b t ≤
      C+c+D.mixedCost A.P + D.growthCost A.P α ε*(2*A.potential w) +
        (t^2*J^2*(A.slice w).ratio)/(4*D.H.lo) := by
  have hp₁ := mul_le_mul_of_nonneg_left (A.weighted_point D w B hp hw ha hr J) (sq_nonneg t)
  have hp₂ := A.vertical_penalty w B hν hb hv
  have hp₃ : D.entropyFactor A.P*t*A.absoluteEntropy w ≤
      ε*t^2*A.I w B + ε*(A.slice w).total α b + D.growthCost A.P α ε*(1+A.M w) :=
    A.weighted_young w B hp hw hα hν hb hε (D.entropyFactor_pos A.P) ht.1 ht.2
  have hp₄ := mul_le_mul_of_nonneg_left (A.potential_controls_mean w)
    (D.growthCost_pos A.P α hε).le
  have hf := A.P.factorConstant_pos
  have he : 2*t*A.entropy w + t^2*A.P.factorConstant*A.absoluteEntropy w ≤
      D.entropyFactor A.P*t*A.absoluteEntropy w := by
    have hh := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (A.entropy_abs w B hp)) (mul_pos two_pos ht.1).le
    unfold Market.entropyFactor
    linarith only [hh,mul_le_mul_of_nonneg_right ht.2
      (mul_nonneg (mul_pos ht.1 hf).le (A.absoluteEntropy_nonneg w))]
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 2)
    (by positivity : 0 ≤ 2*A.P.σ^2*(A.P.ν+1)^2+A.P.factorConstant)
  have hj := (A.slice w).total_ge ((A.slice w).radial hν hb).1
  have h₁ := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hj)
  have h₂ := mul_le_mul_of_nonneg_right hd (mul_nonneg (sq_nonneg t)
    (A.dissipation_nonneg w B))
  have h₃ : A.I w B ≤ A.dissipation w B :=
    le_add_of_nonneg_left (add_nonneg (A.X_nonneg _) (A.Z_nonneg _))
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hε.le (sq_nonneg t))
  unfold adjustedRate weightedLoss Market.mixedCost
  simp only [div_eq_mul_inv] at hp₁ ⊢
  linarith only [hp₁,hp₂,hp₃,hp₄,he,hl,h₁,h₂,h₄]

end Stage

end
end LSV.Calibration.CIR
