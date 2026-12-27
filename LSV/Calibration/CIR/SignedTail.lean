/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SignedBalance
import LSV.Calibration.CIR.SignedExtraction

/-!
# Limit of the full signed right hand side of Section 10.1
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open V5.Parabolic (Field)

open Physical

namespace Limit
variable {F} (L : F.Limit)

variable {K : ℝ≥0} {C δ : ℝ} {β : Field}


def refineRanks (k : ℕ → ℕ) (hk : StrictMono k) : F.Limit where
  σ := L.σ ∘ k
  strict := L.strict.comp hk
  ν := L.ν
  p := L.p
  continuous := L.continuous
  start := L.start
  lives := L.lives
  price := L.price
  narrow t := (L.narrow t).comp hk.tendsto_atTop
  measurable := L.measurable
  nonnegative := L.nonnegative
  density := ⟨L.density.1,fun n => L.density.2.1 (k n),L.density.2.2.comp hk.tendsto_atTop⟩
  slices := L.slices

def signedTotal (K : ℝ≥0) (C δ : ℝ) (β : Field) :=
  F.fixedCost K C δ +
    D.heatFactor P F.m F.α δ*(∫ z, first L.p z ∂(D.model P).base) +
    (∫ z, β z*log (mean L.p z) ∂F.paid)

theorem signed_tail (hw : F.U.mode = .plain) (hr : D.Spatial K) (hd : 0 < δ)
    (hc : 4*δ ≤ D.coercivity P) (hv : ∀ y > 0, F.B.drift y ≤ C)
    (hβ : Score.TimeScore D.T F.Z.Q β) {ε : ℝ} (he : 0 < ε) :
    0 < (L.signedTotal K C δ β + ε)/(2*δ) ∧
    ∃ G : F.Limit, G.p = L.p ∧ G.ν = L.ν ∧
      ∀ n, (∫ s in Ioc 0 D.T, F.spend (G.σ n) s) ≤ (L.signedTotal K C δ β + ε)/(2*δ) := by
  obtain ⟨_,k,hk,h⟩ := L.signed_extraction hw hβ
  let f (n : ℕ) := F.fixedCost K C δ +
    D.heatFactor P F.m F.α δ*(∫ z, F.rankMean (L.σ (k n)) z ∂F.prices) +
    (∫ z, β z*F.rankLog (L.σ (k n)) z ∂F.paid)
  have hl : Tendsto f atTop (𝓝 (L.signedTotal K C δ β)) :=
    (((L.mean_integral.comp hk.tendsto_atTop).const_mul _).const_add _).add h
  have hb (n : ℕ) : 2*δ*(∫ s in Ioc 0 D.T, F.spend (L.σ (k n)) s) ≤ f n :=
    F.signed_balance hw hr hd hc hv hβ _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually
    (gt_mem_nhds (lt_add_of_pos_right (L.signedTotal K C δ β) he)))
  have hp := mul_pos two_pos hd
  refine ⟨div_pos (lt_of_le_of_lt ?_ (hN N le_rfl)) hp,
    L.refineRanks (fun n => k (N+n)) (hk.comp (show StrictMono (fun n : ℕ => N+n) from fun _ _ h => Nat.add_lt_add_left h N)),rfl,rfl,fun n => ?_⟩
  · exact (mul_nonneg hp.le (integral_nonneg (fun _ => F.drain_nonneg _ _ _))).trans (hb N)
  rw [le_div_iff₀ hp,mul_comm]
  exact (hb (N+n)).trans (hN _ (Nat.le_add_right _ _)).le

end Limit

end Sequence

end
end LSV.Calibration.CIR
