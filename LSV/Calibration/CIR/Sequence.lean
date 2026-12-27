/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Frame

/-!
# Select complete systems of corrected moment solutions in both regimes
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

theorem weighted_exists (D : Market) (P : Parameters) (φ : ℕ → smoothCompactTests)
    {b : ℝ} (hb : 1 + 1/min P.ν 1 < b)
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable (fun w => w.2^b) (μ : Measure (ℝ × ℝ))) :
    ∃ F : Sequence D P μ φ, F.U.mode = .weighted ∧ F.b = b ∧ F.m = 2 := by
  obtain ⟨Z,α,hα,ha,hb',K,hQ,hμ,_,hk,h⟩ := weighted_uniform D P hb hy hi
  let G : Frame D P μ φ :=
    ⟨Z,hQ,_,hμ,Weighted.superlinear hα (lt_min_iff.mp ha).2 hb'.le,
      Weighted.barrier P hα ha hb'.le,Weighted.polynomial P hα ha hb'.le,2,le_rfl,α,b,
      hα,(lt_min_iff.mp ha).1,fun _ => ⟨rfl,by linarith⟩,(fun h => nomatch h),K,hk⟩
  have hh (n : ℕ) : ∃ u, G.Valid n u :=
    h (Fin (n+1)) (tests φ n) (penalty n) (penalty_pos n)
  choose u hu using hh
  exact ⟨⟨G,u,hu⟩,rfl,rfl,rfl⟩

theorem plain_exists (D : Market) (P : Parameters) (φ : ℕ → smoothCompactTests)
    {K : ℝ≥0} (hr : D.Spatial K) (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    {β : ℝ × ℝ → ℝ} (hβ : Score.TimeScore D.T ((D.target P).prices μ) β)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ F : Sequence D P μ φ, F.U.mode = .plain ∧ F.m = m := by
  obtain ⟨Z,S,_,hQ,hμ,ht,h⟩ := plain_uniform D P hr hy hi hβ
  obtain ⟨L,hL,h⟩ := h m hm
  obtain ⟨α,hα,ha⟩ := exists_between (lt_min P.positive (by norm_num : (0:ℝ) < 1/2))
  let G : Frame D P μ φ :=
    ⟨Z,hQ,S.potential,hμ,ht,S.barrier P,S.polynomial P,m,hm,α,0,hα,(lt_min_iff.mp ha).1,
      (fun h => nomatch h),fun _ => (lt_min_iff.mp ha).2,L,hL⟩
  have hh (n : ℕ) : ∃ u, G.Valid n u :=
    h (Fin (n+1)) (tests φ n) (penalty n) (penalty_pos n)
  choose u hu using hh
  exact ⟨⟨G,u,hu⟩,rfl,rfl⟩

def dual (n : ℕ) := (F.J n).dualPath (F.u n)

def law (n : ℕ) (s : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  if ht : s ∈ Ioc 0 D.T then
    (F.A n).joint (F.Z.Q s) (D.temp F.m ⟨s,ht⟩) (F.dual n ⟨s,ht⟩) else μ

def spend (n : ℕ) := F.drain n (F.u n)

theorem split_bound (n : ℕ) (t : D.Time) :
    (F.A n).cost (F.Z.Q t) (D.temp F.m t) (F.dual n t) ≤ F.K ∧
    penalty n * ∑ i, (F.dual n t i)^2 ≤ F.K ∧
    (∫ s in Ioc 0 D.T, F.spend n s) ≤ F.K := by
  have h := (F.valid n).2.2.2.2 t
  have hp : 0 ≤ ∫ s in Ioc 0 D.T, F.drain n (F.u n) s :=
    integral_nonneg (fun s => F.drain_nonneg n (F.u n) s)
  have hs := (F.J n).stock_bounds (F.u n) t
  have hh := (le_add_of_nonneg_right hp).trans h
  exact ⟨hs.2.1.trans hh,(le_add_of_nonneg_left hs.1).trans hh,
    (le_add_of_nonneg_left (hs.1.trans hs.2.1)).trans h⟩

end Sequence

end
end LSV.Calibration.CIR
