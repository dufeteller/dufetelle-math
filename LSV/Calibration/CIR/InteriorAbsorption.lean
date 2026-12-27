/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorResolutions

/-!
# Uniform estimates from local resolutions for weak reference equations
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
open SmoothCut (θ C window)
variable (n : ℕ)

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}

variable (s : Dynamic.Tuning p 1 (decay P)) {B H : ℝ}


theorem weak_uniform_layers (D : Market) (K : ℝ)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) :
    ∀ m : ℕ, threshold s ≤ m →
      ∃ B > (0:ℝ), ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ U : Construction (D.withTarget A) P μ m,
        U.InverseMoment p K →
        Nonempty (s.LayerData U.law B U.N U.singular (U.inverseCost p)) := by
  intro m hm
  obtain ⟨hν,hn⟩ := max_le_iff.mp hm
  have hs : s.P ≤ m := by linarith [s.large]
  obtain ⟨L,hL,hb⟩ := uniform_resolutions s D hm
  obtain ⟨C,hC,hc⟩ := uniform_estimates s D K hν hs hi
  obtain ⟨_,_,hd⟩ := uniform_burden s D P K hs hi
  let B := max C (max L (endpointCost P D.T m+3))
  have h₁ : C ≤ B := le_max_left ..
  have h₂ : L ≤ B := (le_max_left ..).trans (le_max_right ..)
  have h₃ : endpointCost P D.T m+3 ≤ B := (le_max_right ..).trans (le_max_right ..)
  refine ⟨B,hC.trans_le h₁,?_⟩
  intro a A ha V ht
  exact V.weak_layers s (hd A ha V ht).integrable ht h₃ (hL.trans_le h₂)
    (hc B h₁ A ha V ht) (hb B h₂ A ha V)

theorem weak_uniform_signed (D : Market) (K : ℝ)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) :
    ∀ m : ℕ, threshold s ≤ m → ∀ ε > (0:ℝ),
      ∃ B : ℝ, ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ U : Construction (D.withTarget A) P μ m,
        U.InverseMoment p K → |U.signed| ≤ ε*U.N+B := by
  intro m hm ε he
  have hs : s.P ≤ m := by linarith [s.large,(max_le_iff.mp hm).2]
  have he' := half_pos he
  obtain ⟨C,hC,hc⟩ := weak_uniform_layers s D K hi m hm
  obtain ⟨B,hb⟩ := uniform_regular s D P K hs hi he'
  obtain ⟨J,_,hj⟩ := s.absorption (Dynamic.Tuning.factor_pos hC) he'
  refine ⟨B+J,?_⟩
  intro a A ha V ht
  have h₁ := hb A ha V ht
  have h₂ := hj _ V.one_le _ (s.blocks_of_data hC V.one_le (hc A ha V ht).some)
  rw [V.separate (s.index rfl).le ht]
  exact (abs_sub _ _).trans (by linarith only [h₁,h₂])

end Quadratic.Construction
end
end LSV.Calibration.CIR
