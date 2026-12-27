/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Thermal
import LSV.Calibration.CIR.Perspective

/-!
# Parameterized averages with growth controlled by the Gibbs inverse scale
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

/-- A continuous integrand at each positive y. On a neighbourhood
of every parameter, growth is at most linear times an inverse scale power. -/
structure Controlled (A : Stage ι) (G : Inputs ι → ℝ → ℝ) : Prop where
  measurable : ∀ z, Measurable (G z)
  continuous : ∀ y > 0, Continuous (fun z => G z y)
  bound : ∀ w, ∃ (n : ℕ) (K : ℝ), 0 < K ∧ ∀ᶠ z in 𝓝 w, ∀ y > 0,
    |G z y| ≤ K * ((1+y)/((A.slice z).scale y)^n)

namespace Controlled
variable {A} {G : Inputs ι → ℝ → ℝ} (h : A.Controlled G)
include h

theorem dominate (w : Inputs ι) :
    ∃ B : ℝ → ℝ, Integrable B ray ∧ ∀ᶠ z in 𝓝 w, ∀ y > 0,
      ‖(A.slice z).u y * G z y‖ ≤ B y := by
  obtain ⟨n,K,hK,hg⟩ := h.bound w
  obtain ⟨B,hB,hb⟩ := (A.variation w).inverse_envelope n
  refine ⟨_,hB.const_mul K,?_⟩
  filter_upwards [hg,hb] with z hz h' y hy
  let S := A.slice z
  have hp := S.u_pos hy
  have hr := S.raw_pos S.psi hy
  rw [norm_mul,Real.norm_of_nonneg hp.le,Real.norm_eq_abs]
  refine (mul_le_mul (mul_le_of_le_one_left hr.le S.L_le_one) (hz y hy)
    (abs_nonneg _) hr.le).trans ?_
  exact le_trans (le_of_eq (by unfold S; ring)) (mul_le_mul_of_nonneg_left (h' y hy) hK.le)

theorem integrable (w : Inputs ι) : Integrable (fun y => (A.slice w).u y * G w y) ray := by
  obtain ⟨_,hi,hb⟩ := h.dominate w
  exact hi.mono' (((A.slice w).measurable_u.mul (h.measurable w)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun y hy => hb.self_of_nhds y hy))

theorem average : Continuous (fun z => ∫ y, (A.slice z).u y * G z y ∂ray) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  obtain ⟨B,hB,hb⟩ := h.dominate w
  exact tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun z => (h.integrable z).aestronglyMeasurable)
    (hb.mono fun _ hz => (ae_restrict_mem measurableSet_Ioi).mono fun _ hy => hz _ hy)
    hB ((ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
      (A.u_tendsto w hy).mul ((h.continuous y hy).tendsto w))

end Controlled

end Stage

end
end LSV.Calibration.CIR
