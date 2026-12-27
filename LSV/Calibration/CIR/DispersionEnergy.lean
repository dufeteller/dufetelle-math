/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DispersionBudget
import LSV.Calibration.CIR.DispersionAbsorb
import LSV.Calibration.CIR.InteriorResolutions

/-!
# Uniform energy under (M) and (10.16) for any inverse exponent above one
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


variable (s : Dynamic.Tuning p (1/2) (decay P))

theorem dispersion_energy (D : Market) (K B J : ℝ) (hJ : 0 < J) (hc : 0 < c)
    (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ))) (hm : threshold s ≤ m) :
    ∃ C : ℝ, ∀ {a : Field} (A : V5.Elliptic a D.T), D.H.SameBounds A →
      ∀ V : Construction (D.withTarget A) P μ m,
        V.N ≤ B+J*V.signed → V.InverseMoment p K → V.Dispersion c → V.N ≤ C := by
  obtain ⟨hν,hn⟩ := max_le_iff.mp hm
  obtain ⟨H,hH,hw⟩ := dispersion_burden D P hc (by linarith [s.large] : 2 ≤ (m:ℝ)) hi
  obtain ⟨L,hL,hb⟩ := uniform_resolutions s D hm
  let E := dispersionExpenses P D.T D.H.hi p K H c m
  have h₁ : 1 ∈ E := by simp [E,dispersionExpenses]
  let R := max (E.max' ⟨1,h₁⟩) (max L (endpointCost P D.T m+3))
  have hl : L ≤ R := le_max_of_le_right (le_max_left ..)
  have he : endpointCost P D.T m+3 ≤ R := le_max_of_le_right (le_max_right ..)
  have hR := hL.trans_le hl
  obtain ⟨C,hC⟩ := energy_from_layers s B hJ hH hR
  refine ⟨C,?_⟩
  intro a A ha V hh ht hd
  have hv := V.dispersion_power s.gt_one hH (hw A ha V hd)
  apply hC V hh (V.separate s.gt_one.le ht) hv
  apply V.weak_layers s hv.integrable ht he hR _ (hb R hl A ha V)
  intro n i
  apply V.dispersion_estimates n i s hc hd hν hH hv ht
  intro x hx
  change x ∈ dispersionExpenses P D.T A.hi p K H c m at hx
  rw [ha.2.1] at hx
  exact (Finset.le_max' E _ hx).trans (le_max_left ..)
end Quadratic.Construction
end
end LSV.Calibration.CIR
