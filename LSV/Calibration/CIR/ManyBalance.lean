/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ManyWitness

/-!
# Finite-dimensional chain rule with density, flux and source in weak form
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


def dot (A P : ι → Field) (z : ℝ × ℝ) := ∑ i, A i z * P i z

def correction (A D F R : ι → Field) (z : ℝ × ℝ) :=
  dot A R z - dot D F z

/-- Lemma 4 in local weak form. The last contraction is the derivative of
the mass coefficients paired with the original fluxes. -/
theorem Equations.balance (H : Equations a b o c d P F R B)
    (hcd : c ≤ d) (W : ∀ i, Budget c d K B S E (F i))
    (hs : Law a b M o φ α) (hw : Pulse c d K L ψ η χ)
    (hm : ∀ i, Measurable (α i)) (hd : ∀ i, ContDiffOn ℝ 1 (α i) (Icc a b))
    {A D : ι → Field} (hv : ∀ i, Witness c d (α i) B (A i) (D i))
    (hi : ∀ i, Integrable (fun z => A i z*P i z) (area c d) ∧
      Integrable (fun z => A i z*F i z) (area c d) ∧
      Integrable (fun z => A i z*R i z) (area c d) ∧
      Integrable (fun z => D i z*F i z) (area c d)) :
    let a := tested ψ η χ (dot A P) (dot A F) (correction A D F R)
    Integrable a (area c d) ∧ (∫ z, a z ∂area c d) = 0 := by
  let g := fun i => component ψ η χ (A i) (D i) (P i) (F i) (R i)
  have he (i : ι) := (hv i).evaluate hw (hi i).1 (hi i).2.1 (hi i).2.2.1 (hi i).2.2.2
  have hh : tested ψ η χ (dot A P) (dot A F) (correction A D F R) =
      fun z => ∑ i, g i z := by
    funext z
    simp only [tested,component,g,correction,dot,mul_sub,Finset.mul_sum,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  dsimp only
  rw [hh]
  refine ⟨integrable_finsetSum _ (fun i _ => (he i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (he i).1)]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => (he i).2.symm) ?_
  exact H.pulse hcd W hs hw hm hd

end Chain.Many
end
end LSV.Calibration.CIR
