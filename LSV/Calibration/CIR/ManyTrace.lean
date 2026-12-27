/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ManyCone

/-!
# Absolute continuity and differentiation along a simultaneous time trace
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


variable {f : ℝ → ι → ℝ}

theorem ac_vector (hf : ∀ i, AbsolutelyContinuousOnInterval (fun s => f s i) c d) :
    AbsolutelyContinuousOnInterval f c d := by
  have hh := tendsto_finsetSum Finset.univ (fun i _ => hf i)
  apply squeeze_zero (fun t => ?_) (fun t => ?_) (by simpa using hh)
  · exact Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)).mpr
  intro i
  rw [Pi.sub_apply,← dist_eq_norm]
  exact Finset.single_le_sum (fun k _ => dist_nonneg) (Finset.mem_univ i)

theorem Bounds.ac (H : Bounds a b L φ)
    (hf : ∀ i, AbsolutelyContinuousOnInterval (fun s => f s i) c d)
    (he : ∀ t ∈ uIcc c d, f t ∈ cone a b o) :
    AbsolutelyContinuousOnInterval (fun t => lift φ o (f t)) c d := by
  have hl := H.pos
  have hh : LipschitzOnWith ⟨L*(2+‖a‖+‖b‖),by positivity⟩ (lift φ o) (cone a b o) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [Real.dist_eq,dist_eq_norm]
    exact H.estimate hp hq
  exact hh.comp_absolutelyContinuousOnInterval he (ac_vector hf)

structure Law (a b : ι → ℝ) (L : ℝ) (o : ι) (φ : (ι → ℝ) → ℝ)
    (α : ι → (ι → ℝ) → ℝ) : Prop extends Bounds a b L φ where
  euler : ∀ p : ι → ℝ, 0 < p o → quot p o ∈ Icc a b →
    lift φ o p = ∑ i, α i (quot p o)*p i
  derivative : ∀ (f : ℝ → ι → ℝ) (t : ℝ) (v : ι → ℝ),
    0 < f t o → quot (f t) o ∈ Icc a b →
    (∀ i, HasDerivAt (fun s => f s i) (v i) t) →
    HasDerivAt (fun s => lift φ o (f s)) (∑ i, α i (quot (f t) o)*v i) t

structure Trace (a b : ι → ℝ) (o : ι) (c d : ℝ) (P D : ℝ → ι → ℝ) : Prop where
  reps : ∃ f : ℝ → ι → ℝ, (∀ i, AbsolutelyContinuousOnInterval (fun t => f t i) c d) ∧
    (∀ t ∈ uIcc c d, f t ∈ cone a b o) ∧
    ∀ᵐ t ∂spanTime c d, f t = P t ∧ 0 < P t o ∧ quot (P t) o ∈ Icc a b ∧
       ∀ i, HasDerivAt (fun s => f s i) (D t i) t

end Chain.Many
end
end LSV.Calibration.CIR
