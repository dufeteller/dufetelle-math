/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogCompact

/-!
# A common moment bound for all the local controls
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

namespace Model
variable (A : Model I Q E)


def size (N : ℕ) (Q E : ℝ × ℝ → ℝ) (r : ℝ) (z : ℝ × ℝ) := bill r Q E z ^ ((N:ℝ)⁻¹)

def control (N : ℕ) (Q E : ℝ × ℝ → ℝ) (l C : ℝ) (n : ℕ) (z : ℝ × ℝ) :=
  C*size N Q E (scale l n) z

include A in
theorem size_ge (N : ℕ) (hr : 0 < r) (hz : z ∈ slab I) : 1 ≤ size N Q E r z :=
  Real.one_le_rpow (A.lower hr hz) (by positivity)

include A in
theorem size_eq (hn : N ≠ 0) (hr : 0 < r) (hz : z ∈ slab I) :
    size N Q E r z ^ N = bill r Q E z :=
  Real.rpow_inv_natCast_pow (zero_le_one.trans (A.lower hr hz)) hn

include A in
theorem local_control (N : ℕ) (hc : 0 ≤ C) (hl : l ∈ Ioc (0:ℝ) 1) (hz : z ∈ slab I) :
    ∃ M, ∀ᶠ w in 𝓝 z, w ∈ slab I ∧ ∀ n, control N Q E l C n w ∈ Icc 0 M := by
  obtain ⟨B,hB⟩ := A.bounded hz
  refine ⟨C*B^((N:ℝ)⁻¹),?_⟩
  filter_upwards [hB] with w hw
  refine ⟨hw.1,fun n => ⟨mul_nonneg hc
    (zero_le_one.trans (A.size_ge N (scale_pos hl.1 n) hw.1)),?_⟩⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (zero_le_one.trans (A.lower (scale_pos hl.1 n) hw.1))
    (hw.2 _ ⟨scale_pos hl.1 n,scale_le hl n⟩) (by positivity)) hc

theorem on_slab (Q : ℝ × ℝ → ℝ) (hτ : ∀ᵐ t ∂τ, t ∈ I) :
    ∀ᵐ z ∂law τ Q, z ∈ slab I :=
  (withDensity_absolutelyContinuous _ _).ae_le (dates hτ)

include A in
theorem moments [SFinite τ] (hτ : ∀ᵐ t ∂τ, t ∈ I) (hn : N ≠ 0)
    (hi : Budget (plane τ) E K) (hk : 0 ≤ K) (hc : 1 ≤ C) (hl : l ∈ Ioc (0:ℝ) 1) :
    Moments (law τ Q) N (C^N*(5*K)) (control N Q E l C) := by
  have hc' := zero_le_one.trans hc
  constructor
  · have hb := A.average hτ one_pos hi
    have hu := hb.dominate (g := fun _ => 1) aestronglyMeasurable_const
      ((on_slab Q hτ).mono fun _ hz => abs_one.le.trans (A.lower one_pos hz))
    exact ⟨hu.1,((le_abs_self _).trans hu.2).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc))⟩
  · intro n
    have hr := scale_pos hl.1 n
    have hb := (A.average hτ hr hi).scale (pow_nonneg hc' N)
    have he : (fun z => control N Q E l C n z^N) =ᵐ[law τ Q]
        (fun z => C^N*bill (scale l n) Q E z) := by
      filter_upwards [on_slab Q hτ] with z hz
      rw [control,mul_pow,A.size_eq hn hr hz]
    exact ⟨hb.integrable.congr he.symm,(integral_congr_ae he).le.trans hb.upper⟩
  filter_upwards [on_slab Q hτ] with z hz
  obtain ⟨M,hM⟩ := A.local_control N hc' hl hz
  exact ⟨M,hM.self_of_nhds.2⟩

end Model

end LogApprox
end
end LSV.Calibration.CIR
