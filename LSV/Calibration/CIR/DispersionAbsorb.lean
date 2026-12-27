/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DispersionEstimates

/-!
# Absorption of paired regular and singular terms at independent costs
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

variable (i : ℕ) {j : ℕ}

variable {c B H : ℝ}


theorem energy_from_layers {w J L : ℝ} (s : Dynamic.Tuning p w (decay P))
    (B : ℝ) (hJ : 0 < J) (hH : 0 < H) (hL : 0 < L) :
    ∃ C : ℝ, ∀ {D : Market} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
      (V : Construction D P μ m), V.N ≤ B+J*V.signed →
      V.signed = V.regular - V.singular → Budget V.law V.burden (H*V.N^(1/p)) →
      Nonempty (s.LayerData V.law L V.N V.singular (V.inverseCost p)) → V.N ≤ C := by
  let ε := 1/(4*J)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨R,hR⟩ := Dynamic.regular_small (Ω := ℝ × ℝ) s.gt_one hH he
  obtain ⟨T,_,hT⟩ := s.absorption (Dynamic.Tuning.factor_pos hL) he
  refine ⟨2*(B+J*(R+T)),?_⟩
  intro D μ m V hh hs hw hd
  obtain ⟨X,W,G,hx,hw,hg,hu,h⟩ := (V.is_regular hw).fields
  have hr := h.trans ((le_abs_self _).trans (hR V.one_le hx hw hg hu).2)
  have ht := (abs_le.mp (hT _ V.one_le _ (s.blocks_of_data hL V.one_le hd.some))).1
  have hb : V.signed ≤ ε*V.N+R+(ε*V.N+T) := by linarith only [hs,hr,ht]
  have hj : J*(ε*V.N+R+(ε*V.N+T)) = V.N/2+J*(R+T) := by
    unfold ε
    field_simp
    ring
  linarith only [hh,hj,mul_le_mul_of_nonneg_left hb hJ.le]
end Quadratic.Construction
end
end LSV.Calibration.CIR
