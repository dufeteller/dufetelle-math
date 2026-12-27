/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassEvolution
import LSV.Calibration.CIR.DynamicResidual
import LSV.Calibration.CIR.InteriorResolutions
import LSV.Calibration.CIR.LocalisedFlux
import LSV.Calibration.CIR.LocalisedSourceBudget
import LSV.Calibration.CIR.LocalisedTime
import LSV.Calibration.CIR.LocalisedPair

/-!
# Global tests and the integrability of the transported current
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


open Chain (area line spanTime row tested)
open scoped ContDiff
open LogApprox (slab time price current ht hx clock)
open InteriorFlow
variable {c d l δ ε J : ℝ} {a e f g Q ψ : Field}
variable {N : ℕ} (A : Gate.Room D.T j c d)

theorem mass_global (hw : Integrable U.burden U.law)
    (H : Interior D c d) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hz : ∀ t, t ∉ Ioo c d → ∀ x, ψ (t,x) = 0) :
    (∫ z, tested ψ (time ψ) (price ψ) (U.increment R n i) (U.massFlux R n i) (U.massSource R n i)
      z ∂U.F.prices) = 0 := by
  obtain ⟨K,L,ht⟩ := Gate.pulse hs hc (hz c (by simp)) (hz d (by simp))
  have he := (U.estimate_sixty_eight R n i H hw ht).2
  rw [Sequence.prices,(Fisher.density_transfer U.F.q U.F.equation.1 _).2]
  rw [← H.restrict] at he
  refine Eq.trans ?_ he
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hu
  have hn : ψ =ᶠ[𝓝 z] fun _ => 0 := by
    have ho : IsOpen (slab (Icc c d))ᶜ := (isClosed_Icc.preimage continuous_fst).isOpen_compl
    filter_upwards [ho.mem_nhds hu] with w h
    exact hz w.1 (fun h' => h (Ioo_subset_Icc_self h')) _
  have hd : fderiv ℝ ψ z = 0 := hn.fderiv_eq.trans (by simp)
  simp [Chain.tested,time,price,hn.eq_of_nhds,hd]

theorem localPair_int : Integrable (fun z => U.β z * U.increment R n i z) U.law :=
  U.beta_int.mul_bdd (U.increment_meas R n i).aestronglyMeasurable
    (U.paid_values.mono fun _ hz => U.increment_bound R n i hz)

theorem massFlux_int (hm : P.ν ≤ m) (h : U.Supply b H) (ht : Budget U.law (U.toll R.k) B) :
    Integrable (U.massFlux R n i) U.law := by
  have hc : Budget U.law (fun _ => (|(1:ℝ)|/1)^(R.k:ℝ)) (mass D.T m) := by
    simpa using U.one_budget
  simpa only [one_mul] using
    (U.estimate_seventy_six_flux R n i hm h ht hc aestronglyMeasurable_const).1

def massTest (e : Field) :=
  tested e (time e) (price e) (U.increment R n i) (U.massFlux R n i) (U.massSource R n i)

theorem movingCap_pos (P : Parameters) : 0 < movingCap P :=
  mul_pos (SmoothCut.pos _) (stepLimit_pos _)

end Quadratic.Construction
end
end LSV.Calibration.CIR
