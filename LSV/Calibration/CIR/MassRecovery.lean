/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassChoice
import LSV.Calibration.CIR.CrossingTotal
import LSV.Calibration.CIR.MomentTelescope
import LSV.Calibration.CIR.MomentCoarse

/-!
# Recovery of the singular term after both dyadic limits
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)

open SmoothCut (C)


open Truncated (Mild depth sourcePower)
variable {u T l γ δ J c : ℝ}


theorem dominated_limit {a f : ℕ → ℝ} {x : ℝ} (h : Summable f)
    (ht : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 x))
    (hf : ∀ i, |a i| ≤ f i) : |x| ≤ ∑' i, f i := by
  refine le_of_tendsto_of_tendsto' ht.abs h.hasSum.tendsto_sum_nat ?_
  intro n
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hf i))

theorem singular_bound {f : ℕ × ℕ → ℝ} {x : ℝ} (h : U.Supply b H)
    (ht : Budget U.law (U.toll R.k) B) (hf : HasSum f x)
    (hu : ∀ n i, |U.localPair R n i| ≤ f (n,i)) :
    |U.singular| ≤ dropCost R B H*U.N^((1+R.exponent)/2)+x := by
  obtain ⟨hd,hb⟩ := U.estimate_sixty_five R h ht
  have ha (n : ℕ) : |U.retainedAction R n| ≤ ∑' i, f (n,i) :=
    dominated_limit (hf.summable.prod_factor n) (U.local_limit R n) (hu n)
  refine (dominated_limit (hd.add hf.summable.prod) U.correction_limit (fun n => ?_)).trans ?_
  · simpa only [sub_add_cancel] using
      (abs_add_le (U.correctionAction n-U.retainedAction R n) (U.retainedAction R n)).trans
        (add_le_add le_rfl (ha n))
  · rw [hd.tsum_add hf.summable.prod,← hf.summable.tsum_prod,hf.tsum_eq]
    exact add_le_add hb le_rfl

/-- The signed estimate that enters (77). Only the source has linear dependence on N. -/
theorem signed_truncated (hm : P.ν ≤ m) (h : U.Supply b H)
    (ht : Budget U.law (U.toll R.k) B) (hr : U.MassResolutions R δ J)
    (hγ : (1+R.α)/2 < γ) (hδ : γ*(1+δ) < Gain.eta P.ν R.k) (hc : c ∈ Ioc (0:ℝ) 1) :
    |U.signed| ≤ √(expense58 P.ν b B H)/2 * U.N^(1/2+1/(2*b)) +
      (dropCost R B H*U.N^((1+R.exponent)/2) +
      fiveTerms R D.H.hi D.T m B H J γ δ c U.N) := by
  rw [U.split_signed]
  refine (abs_sub _ _).trans (add_le_add (U.estimate_fifty_nine R h ht)
    (U.singular_bound R h ht (charge_sum R U.N hγ hδ hc.1) ?_))
  intro n i
  exact U.localPair_charge R n i hm h ht hr
    (length_range (by linarith [R.α_pos]) hc (n,i))

end Quadratic.Construction
end
end LSV.Calibration.CIR
