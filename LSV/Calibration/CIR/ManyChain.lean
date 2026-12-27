/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ManyTime

/-!
# A homogeneous chain rule for a finite collection of balance equations
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain.Many
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {c d t x y δ K L M : ℝ}

open Flux (radius radius_le radius_pos)
open V5 (bump_compact)
variable {o : ι} {p q : ι → ℝ} {φ : (ι → ℝ) → ℝ} {α : ι → (ι → ℝ) → ℝ}

variable {P F R : ι → Field} {B : ℝ × ℝ → ι → ℝ} {S E ψ η χ : Field}


structure Equations (a b : ι → ℝ) (o : ι) (c d : ℝ) (P F R : ι → Field)
    (B : ℝ × ℝ → ι → ℝ) : Prop where
  data : Data a b c d P (P o) B
  terms : ∀ i, Terms c d (P i) (F i) (R i)
  dt : ∀ n : ℕ, ∀ᵐ y : ℝ, Trace a b o c d
    (fun t => smeared P n (t,y)) (fun t => rates F R n (t,y))

theorem Equations.chain (H : Equations a b o c d P F R B)
    (hcd : c ≤ d) (hK : 0 < K) (W : ∀ i, Budget c d K B S E (F i))
    (hs : Law a b M o φ α)
    (ht : ∀ᵐ y : ℝ, TimeTest c d (fun t => ψ (t,y)) (fun t => η (t,y)))
    (ha : ∀ i, ∃ l, Probe a b c d K l ψ (α i) ∧ Probe a b c d K l η (α i)) :
    ∑ i, action c d K ψ η (α i) B (P i) (F i) (R i) = 0 := by
  choose L hv hv' using ha
  have hh (i : ι) := H.data.side_limit (hv i) (hv' i) hK (H.terms i) (W i)
  have hl := tendsto_finsetSum Finset.univ (fun i _ => (hh i).2)
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  refine Eventually.of_forall fun n => Eq.symm ?_
  have hi (i : ι) : Integrable (contribution ψ η o α P F R n i) (area c d) := (hh i).1 n
  change (∑ i, ∫ z, contribution ψ η o α P F R n i z ∂area c d) = 0
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have he := integrable_finsetSum Finset.univ (fun i _ => hi i)
  rw [integral_prod_symm _ he,← MeasureTheory.integral_zero ℝ ℝ]
  apply integral_congr_ae
  filter_upwards [H.dt n,ht] with y hy hty
  simp_rw [contribution_eq]
  exact hy.integrate hs hcd hty

end Chain.Many
end
end LSV.Calibration.CIR
