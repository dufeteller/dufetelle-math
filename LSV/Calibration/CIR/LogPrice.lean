/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogPriceFlow
import LSV.Calibration.V5.ScalarBands

/-!
# Logarithmic approximation for a price density satisfying the V5 score estimate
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


variable {p} {a₀ : ℝ × ℝ → ℝ} {ε : ℝ}

def ScalarBudget (p : PriceDensity T ν) (N : ℕ) (K : ℝ) :=
  V5.ScoreBands T N K (V5.scorePower p N) ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 T),
    Integrable (fun x => |p.score (t,x)|^(N:ℝ)) (ν t : Measure ℝ)

theorem scalar_uniform (ht : 0 < T) (hP : 2 < P) (hε : 0 ≤ ε)
    (hN : 4*P ≤ N) (hm : (N:ℝ)/2 ≤ m) (hk : 0 ≤ K) (hc : 1 ≤ C) :
    ∃ B ≥ (2:ℝ), ∀ {a : ℝ × ℝ → ℝ} {ν : ℝ → ProbabilityMeasure ℝ} {p : PriceDensity T ν},
      Classical p a → (∀ z ∈ slab (Ioo 0 T), |a z| ≤ C ∧ |price a z| ≤ C) →
      ScalarBudget p N K → ∀ l ∈ Ioc (0:ℝ) 1, Resolved (law (clock T m) p.q)
        (slab (Ioo 0 T)) P ε B l (Flow.target p.q) (canonical N p.q l) := by
  have hc' := zero_le_one.trans hc
  have hp : 0 ≤ allowance T m K C N := by unfold allowance fee; positivity
  obtain ⟨B,hB,hh⟩ := lemma_seven hP hε hN hp
  refine ⟨B,hB,?_⟩
  intro a ν p A ha h
  have hi := price_budget p ht hk hc' (by linarith) hm h.1 h.2
  exact hh (A.flow N hc ha) (clock_ae T m) hi

theorem coeff_bound (H : V5.Elliptic a₀ T) (A : Classical p a₀)
    (hc : H.hi ≤ C) (hK : (H.K:ℝ) ≤ C) :
    ∀ z ∈ slab (Ioo 0 T), |a₀ z| ≤ C ∧ |price a₀ z| ≤ C := by
  intro z hz
  have ht := Ioo_subset_Icc_self (show z.1 ∈ Ioo 0 T from hz)
  have he := H.bounds _ ht z.2
  have hd := hx (A.coefficient.contDiffAt
    ((isOpen_Ioo.preimage continuous_fst).mem_nhds hz))
  rw [← hd.deriv,abs_of_pos (H.positive.trans_le he.1)]
  exact ⟨he.2.trans hc,(norm_deriv_le_of_lipschitz (H.lip _ ht)).trans hK⟩

theorem scalar (H : V5.Elliptic a₀ T) (ht : 0 < T) (hP : 2 < P)
    (hε : 0 ≤ ε) (hN : 4*P ≤ N) (hm : (N:ℝ)/2 ≤ m) :
    ∃ B ≥ (2:ℝ), ∀ {ν : ℝ → ProbabilityMeasure ℝ} {p : PriceDensity T ν},
      V5.PriceEquation a₀ T ν → Classical p a₀ →
      ∀ l ∈ Ioc (0:ℝ) 1, Resolved (law (clock T m) p.q)
        (slab (Ioo 0 T)) P ε B l (Flow.target p.q) (canonical N p.q l) := by
  let C := max 1 (max H.hi (H.K:ℝ))
  have hc : 1 ≤ C := le_max_left _ _
  obtain ⟨K,hK,hs⟩ := H.scores ht (show 1 ≤ (N:ℝ) by linarith)
  obtain ⟨B,hB,hh⟩ := scalar_uniform ht hP hε hN hm hK.le hc
  refine ⟨B,hB,?_⟩
  intro ν p hν A
  obtain ⟨hb,hi⟩ := hs hν p
  exact hh A (coeff_bound H A (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _))) ⟨hb,hi.mono fun _ h => h.2⟩

end LogApprox
end
end LSV.Calibration.CIR
