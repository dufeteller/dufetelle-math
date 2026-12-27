/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorUniform

/-!
# Nested cutoffs preserving the logarithmic residual on the active set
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


open Plain (step_one)
variable {z : ℝ × ℝ} {l : ℝ}

structure Room (T : ℝ) (n : ℕ) (c d : ℝ) : Prop where
  pos : 0 < c
  upper : d = T-c
  gap : 6*c < edge T n

theorem room (hT : 0 < T) (n : ℕ) : Room T n (edge T n/8) (T-edge T n/8) :=
  ⟨by linarith [edge_pos hT n],rfl,by linarith [edge_pos hT n]⟩

theorem mask_zero (hr : 0 < r) (ht : t ∉ Ioo r (T-r)) : mask T r t = 0 := by
  simpa only [weight_eq,pow_zero,one_mul] using weight_zero (m := 0) hr ht

def extend (T c : ℝ) (e : Field) (z : ℝ × ℝ) := mask T (3*c) z.1*e z

namespace Room
variable (A : Room T n c d)
include A

theorem active (hk : keep T n z ≠ 0) :
    z.1 ∈ Ioo (2*(3*c)) (T-2*(3*c)) ∧ |z.2| ≤ (radius n)⁻¹ := by
  have hp := A.pos
  have hh := A.gap
  have he : z.1 ∈ Ioo (edge T n) (T-edge T n) := by
    by_contra ht
    exact hk (by rw [keep,mask_zero (by linarith : 0 < edge T n) ht,zero_mul])
  exact ⟨⟨by linarith [he.1],by linarith [he.2]⟩,le_of_not_gt fun h =>
    hk (by rw [keep,space_zero h,mul_zero])⟩

theorem inside (hk : keep T n z ≠ 0) : z.1 ∈ Ioo (c+c) (d-c) := by
  have he := (A.active hk).1
  exact ⟨by linarith [A.pos,he.1],by linarith [A.pos,A.upper,he.2]⟩

theorem agree (hk : keep T n z ≠ 0) (e : Field) : extend T c e =ᶠ[𝓝 z] e := by
  have hp := A.pos
  have ho : IsOpen (slab (Ioo (2*(3*c)) (T-2*(3*c)))) := isOpen_Ioo.preimage continuous_fst
  filter_upwards [ho.mem_nhds (show z ∈ slab _ from (A.active hk).1)] with w hw
  rw [extend,mask,fall,step_one (by positivity : 0 < 3*c) hw.1.le,
    step_one (by positivity : 0 < 3*c) (by linarith [hw.2]),one_mul,one_mul]

theorem nest : Icc (3*c) (T-3*c) ⊆ Ioo (c+c) (d-c) :=
  Icc_subset_Ioo (by linarith [A.pos]) (by linarith [A.pos,A.upper])

theorem smooth (he : ∀ z ∈ slab (Ioo (c+c) (d-c)), ContDiffAt ℝ ∞ e z) :
    ContDiff ℝ ∞ (extend T c e) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z.1 ∈ Icc (3*c) (T-3*c)
  · exact ((mask_smooth T (3*c)).comp contDiff_fst).contDiffAt.mul (he z (A.nest hz))
  have ho : IsOpen (slab (Icc (3*c) (T-3*c)))ᶜ := (isClosed_Icc.preimage continuous_fst).isOpen_compl
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds (x := z) hz] with w hw
  exact mul_eq_zero_of_left (mask_zero (by linarith [A.pos] : 0 < 3*c)
    (T := T) (t := w.1) (fun h => hw (Ioo_subset_Icc_self h))) _

theorem bound (hl : 0 ≤ l) (he : ∀ z ∈ slab (Ioo (c+c) (d-c)), |e z| ≤ 2*l)
    (z : ℝ × ℝ) : |extend T c e z| ≤ 2*l := by
  rw [extend,abs_mul,abs_of_nonneg (mask_range ..).1]
  by_cases hz : z.1 ∈ Ioo (3*c) (T-3*c)
  · exact (mul_le_of_le_one_left (abs_nonneg _) (mask_range ..).2).trans
      (he z (A.nest (Ioo_subset_Icc_self hz)))
  rw [mask_zero (by linarith [A.pos]) hz,zero_mul]
  positivity

end Room

end Gate

end
end LSV.Calibration.CIR
