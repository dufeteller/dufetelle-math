/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GateTime
import LSV.Calibration.CIR.LogCorrection

/-!
# Vanishing price cutoff derivatives and smoothness across the initial and final times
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


open LogApprox (bump bump_smooth bump_one bump_zero)

def space (n : ℕ) (x : ℝ) := bump (radius n*x)

theorem space_smooth (n : ℕ) : ContDiff ℝ ∞ (space n) :=
  bump_smooth.comp (contDiff_const.mul contDiff_id)

theorem space_range (n : ℕ) (x : ℝ) : space n x ∈ Icc 0 1 :=
  ⟨(entropyScalarBump 0).nonneg,(entropyScalarBump 0).le_one⟩

theorem space_zero (h : (radius n)⁻¹ < |x|) : space n x = 0 := by
  apply bump_zero
  rw [abs_mul,abs_of_pos (radius_pos n),← div_le_iff₀' (radius_pos n),one_div]
  exact h.le

theorem space_tendsto (x : ℝ) : Tendsto (fun n => space n x) atTop (𝓝 1) := by
  have hh : Tendsto (fun n => radius n*x) atTop (𝓝 0) := by
    simpa only [zero_mul] using radius_limit.mul_const x
  have he := (bump_smooth.continuous.tendsto 0).comp hh
  rw [bump_one (by norm_num : |(0:ℝ)| ≤ 1/2)] at he
  exact he

theorem space_derivative (n : ℕ) (x : ℝ) :
    deriv (space n) x = deriv bump (radius n*x)*radius n := by
  have hd := (bump_smooth.differentiable (by simp) (radius n*x)).hasDerivAt
  simpa only [mul_one] using! (hd.comp x ((hasDerivAt_id' x).const_mul (radius n))).deriv

theorem space_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, |deriv (space n) x| ≤ C*radius n := by
  have hc : HasCompactSupport bump := (entropyScalarBump 0).hasCompactSupport
  have hs : ContDiff ℝ 1 bump := bump_smooth.of_le (by simp)
  obtain ⟨C,hC⟩ := hc.deriv.exists_bound_of_continuous hs.continuous_deriv_one
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun n x => ?_⟩
  rw [space_derivative,abs_mul,abs_of_pos (radius_pos n)]
  exact mul_le_mul_of_nonneg_right (hC _) (radius_pos n).le

def test (T : ℝ) (m n : ℕ) (e : Field) (z : ℝ × ℝ) :=
  weight T m (edge T n) z.1 * space n z.2 * e z

theorem test_zero (hT : 0 < T) (ht : t ∉ Ioo (edge T n) (T-edge T n)) (x : ℝ) :
    test T m n e (t,x) = 0 := by
  simp [test,weight_zero (m := m) (edge_pos hT n) ht]

theorem test_compact (hT : 0 < T) (m n : ℕ) (e : Field) :
    HasCompactSupport (test T m n e) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (edge T n) (T-edge T n) ×ˢ Icc (-(radius n)⁻¹) (radius n)⁻¹))
  intro z hz
  have hu : z.1 ∈ Ioo (edge T n) (T-edge T n) :=
    by_contra fun h => hz (test_zero hT h z.2)
  refine ⟨Ioo_subset_Icc_self hu,abs_le.mp ?_⟩
  by_contra! h
  exact hz (by simp [test,space_zero h])

theorem test_smooth (hT : 0 < T) (m n : ℕ) (he : ∀ z ∈ slab (Ioo 0 T), ContDiffAt ℝ ∞ e z) :
    ContDiff ℝ ∞ (test T m n e) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ slab (Ioo 0 T)
  · exact ((((weight_smooth T m (edge T n)).comp contDiff_fst).mul
      ((space_smooth n).comp contDiff_snd)).contDiffAt.mul (he z hz))
  have ho : IsOpen (slab (Icc (edge T n) (T-edge T n)))ᶜ :=
    (isClosed_Icc.preimage continuous_fst).isOpen_compl
  have hn : z ∈ (slab (Icc (edge T n) (T-edge T n)))ᶜ := by
    intro h
    exact hz ⟨(edge_pos hT n).trans_le h.1,h.2.trans_lt (sub_lt_self _ (edge_pos hT n))⟩
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hn] with w hw
  exact test_zero hT (fun h => hw (Ioo_subset_Icc_self h)) w.2


end Gate

end
end LSV.Calibration.CIR
