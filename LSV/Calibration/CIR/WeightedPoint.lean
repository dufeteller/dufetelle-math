/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorBound
import LSV.Calibration.CIR.MixedBound
import LSV.Calibration.CIR.WeightedSource

/-!
# Fibrewise coercive estimate after scalar integration by parts
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Market
variable (D : Market) (P : Parameters)

def coercivity := min ((1-D.cap)/2 * D.H.lo) (min ((1-D.cap)/2*P.σ^2) (D.H.lo/8))

theorem coercivity_pos : 0 < D.coercivity P := by
  have hh := D.H.positive
  have hs := P.hs
  have hr := sub_pos.mpr D.strict
  unfold coercivity
  positivity

theorem absorb {a X I Z : ℝ} (ha : D.H.lo ≤ a) (hx : 0 ≤ X) (hi : 0 ≤ I) (hz : 0 ≤ Z) :
    D.coercivity P*(X+Z+I) + D.cap*(a*X+P.σ^2*I)/2 + a/8*Z ≤
      a/2*X + P.σ^2/2*I + a/4*Z := by
  have hr := sub_pos.mpr D.strict
  have h := le_min_iff.mp (show D.coercivity P ≤ min ((1-D.cap)/2 * D.H.lo)
      (min ((1-D.cap)/2*P.σ^2) (D.H.lo/8)) from le_rfl)
  have he := h.1.trans (mul_le_mul_of_nonneg_left ha (half_pos hr).le)
  linarith only [mul_le_mul_of_nonneg_right he hx,
    mul_le_mul_of_nonneg_right (le_min_iff.mp h.2).1 hi,
    mul_le_mul_of_nonneg_right ((le_min_iff.mp h.2).2.trans
      (div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 8))) hz]

end Market

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι) (D : Market) (w : Inputs ι)
  (B : Barrier A.P A.U)

def dissipation := A.X w + A.extra w + A.I w B

theorem dissipation_nonneg : 0 ≤ A.dissipation w B :=
  add_nonneg (add_nonneg (A.X_nonneg _) (A.Z_nonneg _)) (A.I_nonneg _ _)

def adjusted (a ρ J : ℝ) :=
  A.pricePart w.1 w.2.1 a w.2.2 + A.factorWork w B +
    ρ*A.P.σ*√(a/A.M w)*A.mixed w -
    Score.change (A.current w.1 w.2.1) a J w.2.2/2

theorem weighted_point (hp : B.Polynomial) (hw : A.U.mode = .weighted)
    {a ρ : ℝ} (ha : D.H.lo ≤ a) (hr : |ρ| ≤ D.cap) (J : ℝ) :
    A.adjusted w B a ρ J + D.coercivity A.P*A.dissipation w B ≤
      J^2*(A.slice w).ratio/(4*D.H.lo) + 2*A.P.σ^2*(A.P.ν+1)^2 +
        A.P.factorConstant*(A.absoluteEntropy w+1) := by
  have hl := D.H.positive
  have hpos := hl.trans_le ha
  have h₁ := A.absorb_cross w B hp hpos hr
  have h₂ := A.absorb_edge w hpos (hr.trans D.strict.le)
    (show (0:ℝ) < 1/8 by norm_num)
  let F := A.center w.1 w.2.1 hw w.2.2
  have h₃ : F.priceWork a J ≤ -a/2*A.X w - a/4*A.extra w + J^2*(A.slice w).ratio/(4*D.H.lo) := by
    refine (F.price_bound hpos J).trans ?_
    rw [A.X_weighted w hw,A.Z_weighted w hw,A.ratio_eq]
    refine add_le_add le_rfl ?_
    change J^2*(A.M w/(A.slice w).L)/(4*a) ≤ _
    have := A.M_pos w
    have := (A.slice w).L_pos
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h₄ := D.absorb A.P ha (A.X_nonneg w) (A.I_nonneg w B) (A.Z_nonneg w)
  rw [adjusted,A.price_correction _ _ hw _ _ J,A.mixed_formula w B hp,dissipation]
  unfold F at h₃
  have hc := (neg_le_abs _).trans h₁
  have he := (neg_le_abs _).trans h₂
  norm_num at he
  linarith only [h₃,h₄,hc,he,A.factor_bound w B hp]

end Stage

end
end LSV.Calibration.CIR
