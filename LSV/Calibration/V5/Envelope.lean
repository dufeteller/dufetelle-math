/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Diagonal

/-!
# An envelope theorem for a time-dependent moment vector

Only continuity of the optimizers and a bound on the velocity are needed.
-/

open MeasureTheory Set Real
open LSV.Interval (NearDiagonal integral_envelope)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {ι : Type} [Fintype ι]

private theorem coord_on {g : ℝ → ι → ℝ} {S : Set ℝ}
    (hi : IntegrableOn g S) (i : ι) :
    IntegrableOn (fun s => g s i) S :=
  (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).integrable_comp hi

private theorem weighted_on {g : ℝ → ι → ℝ} {a b : ℝ}
    (hi : IntegrableOn g (Icc a b)) {v : ℝ → ι → ℝ} (hv : Continuous v) :
    IntegrableOn (fun s => ∑ i, v s i * g s i) (Icc a b) := by
  apply integrable_finsetSum
  intro i _
  exact IntegrableOn.continuousOn_mul ((continuous_apply i |>.comp hv).continuousOn)
    (coord_on hi i) isCompact_Icc

private theorem weighted_integral {g : ℝ → ι → ℝ} {S : Set ℝ}
    (hi : IntegrableOn g S) (v : ι → ℝ) :
    (∫ s in S, ∑ i, v i * g s i) = ∑ i, v i * (∫ s in S, g s) i := by
  rw [integral_finsetSum _ (fun i _ => (Integrable.const_mul (coord_on hi i) (v i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  exact congrArg (v i * ·)
    ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).integral_comp_comm hi)

private theorem pairing_diff (v w z : ι → ℝ) :
    |(∑ i, v i * z i) - ∑ i, w i * z i| ≤
      dist v w * ((Fintype.card ι : ℝ) * ‖z‖) := by
  rw [← Finset.sum_sub_distrib,dist_eq_norm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, ‖v-w‖ * ‖z‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (norm_le_pi_norm (v-w) i) (norm_le_pi_norm z i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring


theorem envelope_along_moments {a b ε : ℝ} (hab : a ≤ b)
    (F R : ℝ → (ι → ℝ) → ℝ) (θ m g : ℝ → ι → ℝ)
    (hc : Continuous θ) (hi : IntegrableOn g (Icc a b))
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc a b, ‖g s‖ ≤ K)
    (hm : ∀ s ∈ Icc a b, m s = m a + ∫ r in Ioc a s, g r)
    (hmax : ∀ s ∈ Icc a b, ∀ v, (∑ i, v i * m s i) - F s v - ε/2 * ∑ i, (v i)^2 ≤
      (∑ i, θ s i * m s i) - F s (θ s) - ε/2 * ∑ i, (θ s i)^2)
    (hfix : ∀ v, IntegrableOn (fun s => R s v) (Icc a b) ∧
      ∀ s ∈ Icc a b, F s v - F a v = ∫ r in Ioc a s, R r v)
    (hgraph : IntegrableOn (fun s => R s (θ s)) (Icc a b))
    (hmod : NearDiagonal (fun s u => R s (θ u)) a b) :
    let E := fun s => (∑ i, θ s i * m s i) - F s (θ s) - ε/2 * ∑ i, (θ s i)^2
    let J := fun s => (∑ i, θ s i * g s i) - R s (θ s)
    IntegrableOn J (Icc a b) ∧ E b - E a = ∫ r in Ioc a b, J r := by
  let G (s : ℝ) (v : ι → ℝ) := (∑ i, v i * m s i) - F s v - ε/2 * ∑ i, (v i)^2
  let J (s : ℝ) (v : ι → ℝ) := (∑ i, v i * g s i) - R s v
  have hj : IntegrableOn (fun s => J s (θ s)) (Icc a b) := (weighted_on hi hc).sub hgraph
  refine ⟨hj,integral_envelope hab G J θ (fun s hs u _ => hmax _ hs _) ?_ hj ?_⟩
  · intro u _
    have hv : IntegrableOn (fun s => ∑ i, θ u i * g s i) (Icc a b) :=
      weighted_on hi (v := fun _ => θ u) continuous_const
    obtain ⟨hr,he⟩ := hfix (θ u)
    refine ⟨hv.sub hr,fun s h => ?_⟩
    have hsub : Ioc a s ⊆ Icc a b := fun _ hx => ⟨hx.1.le,hx.2.trans h.2⟩
    unfold J G
    rw [integral_sub (hv.mono_set hsub) (hr.mono_set hsub),
      weighted_integral (hi.mono_set hsub), ← he _ h,hm _ h]
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  · intro η hη
    obtain ⟨δ,hδ,hl⟩ := hmod (η/2) (half_pos hη)
    obtain ⟨K,hK,k⟩ := hbound
    let C := (Fintype.card ι : ℝ) * K
    have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hK
    obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn (s := Icc a b)))
      (η/2 / (C+1)) (by positivity)
    refine ⟨min δ r,lt_min hδ hr,fun s h u h' hd => ?_⟩
    have hz := k s h
    have hdist := (lt_div_iff₀ (by positivity : 0 < C+1)).mp
      (hu u h' s h (lt_of_lt_of_le hd (min_le_right _ _)))
    have hh := (pairing_diff (θ u) (θ s) (g s)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)) dist_nonneg)
    change _ ≤ dist (θ u) (θ s) * C at hh
    have hh' := hl s h u h' (lt_of_lt_of_le hd (min_le_left _ _))
    unfold J
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith [show 0 ≤ dist (θ u) (θ s) from dist_nonneg])

end
end LSV.Calibration.V5
