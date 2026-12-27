/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CentralRate

/-!
# The dissipative part of the unweighted rate, independent of the time score
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Market
variable (D : Market) (P : Parameters)

def mixedFactor (K : ℝ≥0) (δ : ℝ) := P.σ^2/δ*D.slopeCost K

def heatFactor (m : ℕ) (α δ : ℝ) :=
  let L := P.ν + logCost P.ν α (P.ν-α) + tailMass P.ν
  (m:ℝ)*D.T^(m-1)*(L+1) + (m:ℝ)^2*D.T^(m-2)/δ

def plainConstant (K : ℝ≥0) (m : ℕ) (C α δ : ℝ) :=
  C + D.T^m*(P.κ*P.ν+D.mixedFactor P K δ) + D.heatFactor P m α δ

theorem mixedFactor_nonneg (K : ℝ≥0) {δ : ℝ} (hd : 0 < δ) :
    0 ≤ D.mixedFactor P K δ :=
  mul_nonneg (div_nonneg (sq_nonneg _) hd.le) (D.slopeCost_nonneg K)

theorem heatFactor_nonneg (m : ℕ) (α : ℝ) {δ : ℝ} (hd : 0 < δ) :
    0 ≤ D.heatFactor P m α δ := by
  have := D.pos
  have := P.positive
  have := tailMass_nonneg P.ν
  unfold heatFactor logCost
  dsimp only
  positivity

end Market

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (D : Market)
  {Q : ℝ → ProbabilityMeasure ℝ} (q : LSV.Interval.PriceDensity D.T Q)
  (m : ℕ) (v : ι → ℝ) (s : D.Time) (B : Barrier A.P A.U)
  (hp : B.Polynomial) (hw : A.U.mode = .plain) {K : ℝ≥0} (hr : D.Spatial K)
  {δ : ℝ} (hd : 0 < δ) (hc : 4*δ ≤ D.coercivity A.P)
include hp hw hr hd hc

theorem centralWork_bound (x : ℝ) :
    let w : Inputs ι := (D.temp m s,v,x)
    A.centralWork D q m v s B x + 3*δ*A.plainFisher B w ≤
      A.P.κ*A.P.ν + D.mixedFactor A.P K δ*(1+q.score (s,x)^2) := by
  intro w
  have hs := Ioc_subset_Icc_self s.2
  have ha := (D.H.bounds s hs x).1
  have hx := A.X_nonneg w
  have hi := A.I_nonneg w B
  have h₁ := D.absorb A.P ha hx hi (le_refl 0)
  have h₂ : -(A.mixedCoefficient D m (s,v,x)*A.cross w B) ≤
      D.cap*(D.a (s,x)*A.X w+A.P.σ^2*A.I w B)/2 :=
    (neg_le_abs _).trans (A.absorb_cross w B hp (D.H.positive.trans_le ha) (D.bound s hs x))
  have h₃ := A.mixedAfter_cost D q (D.temp m s) v s B hp hw hr hd x
  have h₄ := mul_le_mul_of_nonneg_right hc (add_nonneg hx hi)
  dsimp only [centralWork,plainFisher,Market.mixedFactor]
  dsimp only [w] at *
  linarith only [h₁,h₂,h₃,h₄,mul_nonneg hd.le hx]

theorem centralRate_bound (hm : 2 ≤ m) {α C : ℝ}
    (hα : 0 < α) (ha : α < min A.P.ν (1/2)) (hv : ∀ y > 0, B.drift y ≤ C) (x : ℝ) :
    let w : Inputs ι := (D.temp m s,v,x)
    A.centralRate D q m v s x + 2*δ*(s.val^m*A.plainFisher B w) ≤
      D.plainConstant A.P K m C α δ + D.heatFactor A.P m α δ*A.M w +
        (D.mixedFactor A.P K δ*s.val^m)*q.score (s,x)^2 := by
  intro w
  have h₁ := mul_le_mul_of_nonneg_left (A.centralWork_bound D q m v s B hp hw hr hd hc x)
    (pow_nonneg s.2.1.le m)
  have h₂ : (m:ℝ)*s.val^(m-1)*A.entropy w ≤
      δ*s.val^m*A.I w B + D.heatFactor A.P m α δ*(1+A.M w) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (A.entropy_abs w B hp))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg s.2.1.le _))).trans
      (A.plain_young w B hp hw hα ha hd s.2.1 s.2.2 hm)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.2.1.le s.2.2 m)
    (add_nonneg (mul_pos A.P.hk A.P.positive).le (D.mixedFactor_nonneg A.P K hd))
  have h₄ := mul_nonneg (mul_nonneg hd.le (pow_nonneg s.2.1.le m)) (A.X_nonneg w)
  rw [A.centralRate_eq D q m v s B hp hw]
  unfold Market.plainConstant
  dsimp only [plainFisher,w] at *
  linarith only [h₁,h₂,h₃,h₄,A.vertical_upper (D.temp m s,v,x) B hv]

end Stage

end
end LSV.Calibration.CIR
