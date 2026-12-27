/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogRates

/-!
# One integrable envelope for every radius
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

variable {Ω : Type} {H : ℕ → Ω → ℝ} {z : Ω}

variable [MeasurableSpace Ω] {μ : Measure Ω} {D : ℕ → Ω → ℝ}


def total (N : ℕ) (D : ℕ → Ω → ℝ) (z : Ω) := 1+∑' n, radius n*(D n z)^N
def envelope (N : ℕ) (D : ℕ → Ω → ℝ) (z : Ω) := total N D z ^ ((N:ℝ)⁻¹)

structure Moments (μ : Measure Ω) (N : ℕ) (K : ℝ) (D : ℕ → Ω → ℝ) : Prop where
  mass : Budget μ (fun _ => 1) K
  bound : ∀ n, Budget μ (fun z => D n z^N) K
  finite : ∀ᵐ z ∂μ, ∃ M, ∀ n, D n z ∈ Icc 0 M

omit [MeasurableSpace Ω] in
theorem finite_sum (N : ℕ) (hd : ∃ M, ∀ n, D n z ∈ Icc 0 M) :
    Summable fun n => radius n*D n z^N := by
  obtain ⟨M,hm⟩ := hd
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (radius_pos n).le
    (pow_nonneg (hm n).1 _)) (fun n => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hm n).1 (hm n).2 _) (radius_pos _).le) (radius_sums.summable.mul_right (M^N))

omit [MeasurableSpace Ω] in
theorem envelope_bound (hn : N ≠ 0) (hd : ∃ M, ∀ n, D n z ∈ Icc 0 M) :
    1 ≤ envelope N D z ∧ envelope N D z^N = total N D z ∧
    ∀ n, radius n*D n z ≤ envelope N D z := by
  have hs := finite_sum N hd
  obtain ⟨M,hm⟩ := hd
  have hp (n : ℕ) : 0 ≤ radius n*D n z^N :=
    mul_nonneg (radius_pos _).le (pow_nonneg (hm n).1 _)
  have ht : 1 ≤ total N D z := le_add_of_nonneg_right (tsum_nonneg hp)
  have he : envelope N D z^N = total N D z :=
    Real.rpow_inv_natCast_pow (zero_le_one.trans ht) hn
  have h₁ : 1 ≤ envelope N D z := Real.one_le_rpow ht (by positivity)
  refine ⟨h₁,he,fun n => ?_⟩
  apply le_of_pow_le_pow_left₀ hn (zero_le_one.trans h₁)
  rw [he,mul_pow]
  have hr : radius n^N ≤ radius n := by
    simpa using pow_le_pow_of_le_one (radius_pos n).le (radius_le n)
      (show 1 ≤ N from Nat.one_le_iff_ne_zero.mpr hn)
  exact (mul_le_mul_of_nonneg_right hr (pow_nonneg (hm n).1 _)).trans
    ((hs.le_tsum n (fun i _ => hp i)).trans (le_add_of_nonneg_left zero_le_one))

theorem Moments.total_budget (h : Moments μ N K D) (hk : 0 ≤ K) :
    Budget μ (total N D) (3*K) := by
  let f := fun (n : ℕ) (z : Ω) => radius n*D n z^N
  let g := fun (m : ℕ) (z : Ω) => 1+∑ i ∈ Finset.range m, f i z
  have hf (i : ℕ) : Budget μ (f i) (radius i*K) := (h.bound i).scale (radius_pos i).le
  have hi (m : ℕ) : Integrable (fun z => ∑ i ∈ Finset.range m, f i z) μ :=
    integrable_finsetSum _ fun i _ => (hf i).integrable
  have hg (m : ℕ) : Integrable (g m) μ := h.mass.integrable.add (hi m)
  have hs : ∀ᵐ z ∂μ, Tendsto (fun n => g n z) atTop (𝓝 (total N D z)) :=
    h.finite.mono fun z hz => (finite_sum N hz).hasSum.tendsto_sum_nat.const_add 1
  have hp : ∀ᵐ z ∂μ, ∀ n, 0 ≤ g n z := by
    filter_upwards [h.finite] with z hz
    obtain ⟨M,hm⟩ := hz
    exact fun n => add_nonneg zero_le_one (Finset.sum_nonneg fun i _ =>
      mul_nonneg (radius_pos i).le (pow_nonneg (hm i).1 _))
  have he := aestronglyMeasurable_of_tendsto_ae _ (fun n => (hg n).aestronglyMeasurable) hs
  suffices hh : Integrable (total N D) μ ∧ (∫ z, total N D z ∂μ) ≤ 3*K from ⟨hh.1,hh.2⟩
  refine nonnegative_fatou_bound g _ _ hg he (fun n => hp.mono fun _ hz => hz n)
    ((hp.and hs).mono fun _ hz => ge_of_tendsto hz.2 (Eventually.of_forall hz.1)) ?_ hs
  intro m
  unfold g
  rw [integral_add h.mass.integrable (hi _),integral_finsetSum _ (fun i _ => (hf i).integrable)]
  apply (add_le_add h.mass.upper (Finset.sum_le_sum (fun i _ => (hf i).upper))).trans
  rw [← Finset.sum_mul]
  linarith [mul_le_mul_of_nonneg_right (radius_bound m) hk]

end LogApprox
end
end LSV.Calibration.CIR
