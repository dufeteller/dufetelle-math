/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GatePulse

/-!
# A global weak identity for smooth tests supported in the positive time interval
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


open LogApprox (slab time price)

theorem Interior.restrict (H : Interior D c d) :
    (Fisher.plane D.T).restrict (slab (Icc c d)) = area c d := by
  have heq : slab (Icc c d) = Icc c d ×ˢ (univ : Set ℝ) := by
    ext z
    simp [slab]
  rw [heq,Fisher.plane,← Measure.restrict_prod_eq_prod_univ]
  have he : (Fisher.times D.T).restrict (Icc c d) = spanTime c d := by
    unfold Fisher.times
    rw [Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (show Icc c d ⊆ Ioc 0 D.T from
        fun _ h => ⟨H.pos.trans_le h.1,h.2.trans H.le⟩)]
  rw [he]

theorem global_balance (hw : Integrable U.burden U.law)
    (H : Interior D c d) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hz : ∀ t, t ∉ Ioo c d → ∀ x, ψ (t,x) = 0) :
    (∫ z, tested ψ (time ψ) (price ψ) (U.jump n i) (U.flowDelta n i) (U.sourceDelta n i)
      z ∂U.F.prices) = 0 := by
  obtain ⟨K,L,ht⟩ := Gate.pulse hs hc (hz c (by simp)) (hz d (by simp))
  have he := (U.adjacent_balance n i H hw ht).2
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
  simp [tested,time,price,hn.eq_of_nhds,hd]

end Quadratic.Construction
end
end LSV.Calibration.CIR
