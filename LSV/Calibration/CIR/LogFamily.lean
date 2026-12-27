/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogPrice

/-!
# Lemma 7 uniformly over all smooth classical targets with common ellipticity and price Lipschitz bounds
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

variable {T m j s : ℝ}

open LSV.Interval (PriceDensity)
open ProbabilityTheory
variable {ν : ℝ → ProbabilityMeasure ℝ} (p : PriceDensity T ν) {G : ℝ × ℝ → ℝ}


variable {a₀ : ℝ × ℝ → ℝ} {ε : ℝ}

theorem common_budget (H : V5.Elliptic a₀ T) (ht : 0 < T)
    (hn : 1 ≤ (N:ℝ)) (hm : (N:ℝ)/2 ≤ m) :
    ∃ B ≥ (0:ℝ), ∀ {a : ℝ × ℝ → ℝ} (A : V5.Elliptic a T)
      {ν : ℝ → ProbabilityMeasure ℝ} {p : PriceDensity T ν}, H.SameBounds A →
      V5.PriceEquation a T ν → Classical p a →
      ∃ E, Flow (Ioo 0 T) N p.q (current p a) E ∧ Budget (plane (clock T m)) E B := by
  let C := max 1 (max H.hi (H.K:ℝ))
  have hc : 1 ≤ C := le_max_left _ _
  have hc' := zero_le_one.trans hc
  obtain ⟨K,hK,hs⟩ := H.uniform_scores ht hn
  refine ⟨allowance T m K C N,by unfold allowance fee; positivity,?_⟩
  intro a A ν p he hν hp
  obtain ⟨hb,hi⟩ := hs A he hν p
  have hh : A.hi ≤ C := he.2.1.le.trans (le_max_of_le_right (le_max_left _ _))
  have hk : (A.K:ℝ) ≤ C := by rw [he.2.2]; exact le_max_of_le_right (le_max_right _ _)
  exact ⟨_,hp.flow N hc (coeff_bound A hp hh hk),
    price_budget p ht hK.le hc' (by linarith) hm hb (hi.mono fun _ h => h.2)⟩

/-- The order N and the threshold N/2 for the time weight are independent
of the smooth target. Only lo, hi, K and the horizon are shared. -/
theorem uniform (H : V5.Elliptic a₀ T) (ht : 0 < T) (hP : 2 < P) (hε : 0 ≤ ε) :
    ∃ N : ℕ, 4*P ≤ N ∧ ∀ m : ℝ, (N:ℝ)/2 ≤ m → ∃ B ≥ (2:ℝ),
      ∀ {a : ℝ × ℝ → ℝ} (A : V5.Elliptic a T)
        {ν : ℝ → ProbabilityMeasure ℝ} {p : PriceDensity T ν}, H.SameBounds A →
        V5.PriceEquation a T ν → Classical p a → ∀ l ∈ Ioc (0:ℝ) 1,
        Resolved (law (clock T m) p.q) (slab (Ioo 0 T)) P ε B l
          (Flow.target p.q) (canonical N p.q l) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4*P)
  refine ⟨N,hN.le,fun m hm => ?_⟩
  obtain ⟨K,hK,hh⟩ := common_budget H ht (by linarith : 1 ≤ (N:ℝ)) hm
  obtain ⟨B,hB,h⟩ := lemma_seven hP hε hN.le hK
  refine ⟨B,hB,?_⟩
  intro a A ν p he hν hp
  obtain ⟨E,h₁,h₂⟩ := hh A he hν hp
  exact h h₁ (clock_ae T m) h₂

theorem uniform_split {s w ξ : ℝ} (H : V5.Elliptic a₀ T) (ht : 0 < T)
    (S : Dynamic.Tuning s w ξ) (hN : 4*S.P ≤ N) (hm : (N:ℝ)/2 ≤ m) :
    ∃ B ≥ (2:ℝ), ∀ {a : ℝ × ℝ → ℝ} (A : V5.Elliptic a T)
      {ν : ℝ → ProbabilityMeasure ℝ} {p : PriceDensity T ν}, H.SameBounds A →
      V5.PriceEquation a T ν → Classical p a → ∀ l ∈ Ioc (0:ℝ) 1,
      let b := canonical N p.q l
      let e := Flow.target p.q - b
      S.Split (law (clock T m) p.q) B l (time b) (price e) e := by
  obtain ⟨K,hK,hh⟩ := common_budget H ht (by linarith [S.large] : 1 ≤ (N:ℝ)) hm
  obtain ⟨B,hB,h⟩ := dynamic_split S hN hK
  refine ⟨B,hB,?_⟩
  intro a A ν p he hν hp
  obtain ⟨E,h₁,h₂⟩ := hh A he hν hp
  exact h h₁ (clock_ae T m) h₂

end LogApprox
end
end LSV.Calibration.CIR
