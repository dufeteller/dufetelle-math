/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RigidityLaw

/-!
# Countably many smooth probes supported away from zero
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Rigidity
variable {α : Type*} [MeasurableSpace α] {A B : Measure α} {p : α → ℝ}

variable {K S : Measure ℝ} {Γ : Measure (ℝ × ℝ)}

open scoped ContDiff
variable {a b c d : ℚ} {n : ℕ} {x : ℝ}


def probe (a b : ℚ) (n : ℕ) (x : ℝ) :=
  smoothTransition ((x-max 0 (a:ℝ))*(n:ℝ)-1) * smoothTransition (((b:ℝ)-x)*(n:ℝ)-1)

theorem probe_smooth (a b : ℚ) (n : ℕ) : ContDiff ℝ ∞ (probe a b n) := by
  unfold probe
  exact (smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun x : ℝ => (x-max 0 (a:ℝ))*(n:ℝ)-1))).mul
    (smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun x : ℝ => ((b:ℝ)-x)*(n:ℝ)-1)))

theorem probe_range (a b : ℚ) (n : ℕ) (x : ℝ) : probe a b n x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)⟩

theorem probe_support (a b : ℚ) (n : ℕ) :
    tsupport (probe a b n) ⊆ Icc (1/((n:ℝ)+1)) (b:ℝ) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hh : probe a b n x ≠ 0 := hx
  have ha := le_max_left (0:ℝ) (a:ℝ)
  constructor
  · by_contra! h
    have hu := (lt_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp h
    have hl : (x-max 0 (a:ℝ))*(n:ℝ)-1 ≤ 0 := by
      by_cases hp : 0 ≤ x
      · nlinarith only [hu,hp,mul_nonneg ha (Nat.cast_nonneg (α := ℝ) n)]
      exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((not_le.mp hp).le.trans ha)) (by positivity)).trans zero_le_one)
    exact hh (by simp [probe,smoothTransition.zero_of_nonpos hl])
  · by_contra! h
    have hu : ((b:ℝ)-x)*(n:ℝ)-1 ≤ 0 := sub_nonpos.mpr
      ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (by positivity)).trans zero_le_one)
    exact hh (by simp [probe,smoothTransition.zero_of_nonpos hu])

theorem probe_compact (a b : ℚ) (n : ℕ) : HasCompactSupport (probe a b n) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (probe_support a b n)

theorem probe_limit (a b : ℚ) (hx : 0 < x) :
    Tendsto (fun n => probe a b n x) atTop (𝓝 ((Ioo (a:ℝ) b).indicator 1 x)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : x ∈ Ioo (a:ℝ) b
  · rw [indicator_of_mem h]
    have hp := sub_pos.mpr (max_lt hx h.1)
    have hq := sub_pos.mpr h.2
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/(x-max 0 (a:ℝ)))),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/((b:ℝ)-x)))] with n h₁ h₂
    have hl := (div_le_iff₀ hp).mp h₁
    have hr := (div_le_iff₀ hq).mp h₂
    rw [probe,smoothTransition.one_of_one_le (by linarith),smoothTransition.one_of_one_le
      (by linarith),one_mul,Pi.one_apply]
  rw [indicator_of_notMem h]
  refine Eventually.of_forall fun n => ?_
  rcases not_and_or.mp h with h|h
  · have hu : (x-max 0 (a:ℝ))*(n:ℝ)-1 ≤ 0 := sub_nonpos.mpr
      ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((le_of_not_gt h).trans (le_max_right ..)))
        (by positivity)).trans zero_le_one)
    simp [probe,smoothTransition.zero_of_nonpos hu]
  have hu : ((b:ℝ)-x)*(n:ℝ)-1 ≤ 0 := sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) (by positivity)).trans zero_le_one)
  simp [probe,smoothTransition.zero_of_nonpos hu]


end Rigidity

end
end LSV.Calibration.CIR
