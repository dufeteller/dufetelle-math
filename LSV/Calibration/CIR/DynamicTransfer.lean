/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicPair
import LSV.Calibration.CIR.DynamicSummation

/-!
# The four terms after transferring the time derivative
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Dynamic
open Flux (radius radius_pos radius_le)
variable {p w ξ r B c N L K A η b ε : ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g u v D : Ω → ℝ}

namespace Tuning
variable (S : Tuning p w ξ)


variable {l Z : ℝ} {F R T X e : Ω → ℝ}

/-- The derivatives of the two parts of log q and the undifferentiated
error. The integrals are with respect to the weighted price measure. -/
structure Split (μ : Measure Ω) (K l : ℝ) (T X e : Ω → ℝ) : Prop where
  time : S.Test μ T K (l^(-1-S.η))
  price : S.Test μ X K 1
  remainder : ∀ᵐ z ∂μ, |e z| ≤ K*l

/-- Weak integration by parts. The right side accounts for time cutoffs
and the derivative of the time weight, without endpoint traces. -/
def Transfer (μ : Measure Ω) (K L A l : ℝ) (D F R T X e : Ω → ℝ) :=
  |A - ((∫ z, T z*D z ∂μ) + (∫ z, X z*F z ∂μ) - ∫ z, e z*R z ∂μ)| ≤ K*L*l

structure Estimates (_S : Tuning p w ξ) (μ : Measure Ω) (K L N r B : ℝ) (D F R f u v : Ω → ℝ) : Prop where
  energy : Budget μ (fun z => f z^2) (K*N)
  boundary : Budget μ (fun z => u z^2) (K*r^ξ)
  moment : Budget μ v (K*N)
  density : Localized p (K*L*√r) B D f u v μ
  flux : Localized p (K*L*B^w) B F f u v μ
  source : Budget μ (fun z => |R z|) (K*L*√(B/r)*N)

def factor (K : ℝ) := 4*K^2+K

theorem factor_pos (hk : 0 < K) : 0 < factor K := by unfold factor; positivity

theorem transfer_bound (hk : 0 < K) (hL : 0 < L) (hn : 0 < N) (hr : 0 < r)
    (hb : 0 < B) (hl : 0 < l)
    (h : S.Estimates μ K L N r B D F R f u v)
    (ht : S.Split μ K l T X e) (hi : Transfer μ K L A l D F R T X e)
    (hm : AEStronglyMeasurable (fun z => T z*D z) μ)
    (hm' : AEStronglyMeasurable (fun z => X z*F z) μ)
    (hm'' : AEStronglyMeasurable (fun z => e z*R z) μ) :
    |A| ≤ factor K * L * S.cost l N r B := by
  have hd := (S.pairing hn hr hb (by positivity : 0 < l^(-1-S.η)) (by positivity : 0 ≤ K*L*√r)
    h.energy h.boundary h.moment ht.time h.density hm).2
  have hf := (S.pairing hn hr hb one_pos (by positivity : 0 ≤ K*L*B^w)
    h.energy h.boundary h.moment ht.price h.flux hm').2
  have he := ((h.source.scale (by positivity : 0 ≤ K*l)).dominate hm'' (by
    filter_upwards [ht.remainder] with z hz
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _))).2
  unfold Transfer at hi
  have hu : |A| ≤ 4*K*(K*L*√r)*√N*S.delta N r B*l^(-1-S.η) +
      4*K*(K*L*B^w)*√N*S.delta N r B*1 + K*l*(K*L*√(B/r)*N) + K*L*l := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,(abs_le.mp hd).1,
      (abs_le.mp hd).2,(abs_le.mp hf).1,(abs_le.mp hf).2,(abs_le.mp he).1,(abs_le.mp he).2]
  have hp : 0 < S.delta N r B := by unfold delta; positivity
  apply hu.trans
  rw [factor,cost]
  linarith only [show 0 ≤ K*L*(√r*l^(-1-S.η)+B^w)*√N*S.delta N r B by positivity,
    show 0 ≤ (3*K^2+K)*L*l*√(B/r)*N by positivity,show 0 ≤ 4*K^2*L*l by positivity]

end Tuning

end Dynamic

end
end LSV.Calibration.CIR
