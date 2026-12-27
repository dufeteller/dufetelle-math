/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GateDerivative

/-!
# Simultaneous removal of the time and spatial multipliers in the integrable terms
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
open V5.Parabolic (Field)
open LogApprox (slab time price ht hx)
open Flux (radius radius_pos radius_le radius_limit)
namespace Gate
variable {ψ e : Field} {T c d K x t r : ℝ} {m n : ℕ}


variable {f g : Field} {μ : Measure (ℝ × ℝ)}

def inside (T : ℝ) (n : ℕ) (f g : Field) (z : ℝ × ℝ) :=
  keep T n z*f z-spill T n z*g z

theorem limit (hμ : ∀ᵐ z ∂μ, z ∈ slab (Ioo 0 T)) (hf : Integrable f μ)
    (hg : Integrable g μ) :
    (∀ n, Integrable (inside T n f g) μ) ∧
    Tendsto (fun n => ∫ z, inside T n f g z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) := by
  obtain ⟨B,hB,hb⟩ := space_bound
  have ha (n : ℕ) : AEStronglyMeasurable (inside T n f g) μ :=
    ((keep_meas T n).aestronglyMeasurable.mul hf.aestronglyMeasurable).sub
      ((spill_meas T n).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  have he (n : ℕ) : ∀ᵐ z ∂μ, ‖inside T n f g z‖ ≤ ‖f z‖+B*‖g z‖ := by
    refine ae_of_all _ fun z => (norm_sub_le ..).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (keep_bound ..))
      (mul_le_mul_of_nonneg_right ((spill_bound hb T n z).trans
        (mul_le_of_le_one_right hB (radius_le _))) (norm_nonneg _))
  have hi := hf.norm.fun_add (hg.norm.const_mul B)
  refine ⟨fun n => hi.mono' (ha n) (he n),
    tendsto_integral_of_dominated_convergence _ ha hi he ?_⟩
  filter_upwards [hμ] with z hz
  have h₁ : Tendsto (fun n => keep T n z) atTop (𝓝 1) := by
    simpa only [one_mul] using! (mask_tendsto (t := z.1) hz).mul (space_tendsto z.2)
  have h₂ : Tendsto (fun n => spill T n z) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => spill_bound hb T n z) ?_
    simpa only [mul_zero] using radius_limit.const_mul B
  simpa only [inside,one_mul,zero_mul,sub_zero] using
    (h₁.mul_const (f z)).sub (h₂.mul_const (g z))


end Gate

end
end LSV.Calibration.CIR
