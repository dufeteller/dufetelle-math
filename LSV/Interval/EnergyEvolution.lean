/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Envelope
import LSV.Interval.FiniteExistence

/-!
# Evolution of the corrected Galerkin energy

A time identity at fixed parameter and a uniform modulus for its rate
give the integral energy identity along the actual continuous parameter.
No time derivative of the inverse moment map is needed.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι : Type*} [Fintype ι]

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

variable {d : Model} {P : Potential d} {D : Directions d}

namespace Window

variable (W : Window P ι) (Q : ℝ → ProbabilityMeasure ℝ)

/-- The temporal input concerns the *uncorrected*, price-averaged
log-partition only. The quadratic term is constant at frozen parameter. -/
def frozen (s : ℝ) (v : ι → ℝ) :=
  ∫ x, (W.family s).psi v x ∂(Q s : Measure ℝ)

def power (φ : ι → InteriorTest d) (R : ℝ → (ι → ℝ) → ℝ)
    (s : ℝ) (v : ι → ℝ) :=
  (∑ i, v i * W.rhs Q φ s v i) - R s v

theorem energy_evolution (B : Bounds P D) (A : Target d)
    (φ : ι → InteriorTest d) (m₀ : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (θ : ℝ → ι → ℝ) (hc : Continuous θ)
    (hi : IntegrableOn (fun s => W.rhs Q φ s (θ s)) (Icc W.τ d.T))
    (hsol : ∀ t ∈ Icc W.τ d.T, corrected ((W.family t).raw (Q t)) ε (θ t) =
      m₀ + ∫ s in Ioc W.τ t, W.rhs Q φ s (θ s))
    (R : ℝ → (ι → ℝ) → ℝ)
    (hfix : ∀ v, IntegrableOn (fun s => R s v) (Icc W.τ d.T) ∧
      ∀ t ∈ Icc W.τ d.T, W.frozen Q t v - W.frozen Q W.τ v = ∫ s in Ioc W.τ t, R s v)
    (hgraph : IntegrableOn (fun s => R s (θ s)) (Icc W.τ d.T))
    (hmod : ∀ η > 0, ∃ δ > 0, ∀ s ∈ Icc W.τ d.T, ∀ u ∈ Icc W.τ d.T,
      dist u s < δ → |R s (θ u) - R s (θ s)| ≤ η) :
    IntegrableOn (fun s => W.power Q φ R s (θ s)) (Icc W.τ d.T) ∧
    ∀ t ∈ Icc W.τ d.T, (W.family t).energy (Q t) ε (θ t) -
      (W.family W.τ).energy (Q W.τ) ε (θ W.τ) =
        ∫ s in Ioc W.τ t, W.power Q φ R s (θ s) := by
  let g := fun s => W.rhs Q φ s (θ s)
  let m := fun t => m₀ + ∫ s in Ioc W.τ t, g s
  let F := fun t (v : ι → ℝ) => (∑ i, v i * m t i) - (W.family t).potential (Q t) ε v
  let J := fun s (v : ι → ℝ) => (∑ i, v i * g s i) - R s v
  have hj : IntegrableOn (fun s => J s (θ s)) (Icc W.τ d.T) :=
    (weighted_on hi hc).sub hgraph
  refine ⟨hj,fun t ht => ?_⟩
  have hs : Icc W.τ t ⊆ Icc W.τ d.T := Icc_subset_Icc_right ht.2
  have hf (s : ℝ) (hs : s ∈ Icc W.τ d.T) :
      (W.family s).energy (Q s) ε (θ s) = F s (θ s) := by
    rw [Family.dual_identity,hsol _ hs]
  rw [hf t ht,hf W.τ (left_mem_Icc.mpr W.hτ.2)]
  refine integral_envelope ht.1 F J θ ?_ ?_ (hj.mono_set hs) ?_
  · intro s h u _
    have hl := (W.family s).potential_support (Q s) ε (θ s) (θ u)
    have hn : 0 ≤ ε/2 * ∑ i, (θ u i - θ s i)^2 := by positivity
    rw [hsol s (hs h)] at hl
    simp only [sub_mul,Finset.sum_sub_distrib] at hl
    unfold F m g
    linarith
  · intro u _
    have hv : IntegrableOn (fun s => ∑ i, θ u i * g s i) (Icc W.τ d.T) :=
      weighted_on hi (v := fun _ => θ u) continuous_const
    obtain ⟨hr,he⟩ := hfix (θ u)
    refine ⟨(hv.sub hr).mono_set hs,fun s h => ?_⟩
    have hsub : Ioc W.τ s ⊆ Icc W.τ d.T :=
      fun _ hx => ⟨hx.1.le,hx.2.trans (hs h).2⟩
    unfold J
    rw [integral_sub (hv.mono_set hsub) (hr.mono_set hsub),
      weighted_integral (hi.mono_set hsub), ← he _ (hs h)]
    simp only [F,m,g,Ioc_self,setIntegral_empty,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,Pi.add_apply,mul_add,
      Finset.sum_add_distrib,Family.potential,frozen]
    ring
  · intro η hη
    obtain ⟨δ,hδ,hl⟩ := hmod (η/2) (half_pos hη)
    let k := fun i => (φ i).columns B A
    let C := (Fintype.card ι : ℝ) * ‖size k‖
    have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn (s := Icc W.τ d.T)))
      (η/2 / (C+1)) (by positivity)
    refine ⟨min δ r,lt_min hδ hr,fun s h u h' hd => ?_⟩
    have hz : ‖g s‖ ≤ ‖size k‖ := by
      have hb := W.generator_bound Q B k s (θ s)
      rw [show W.generator Q k = W.rhs Q φ from W.generator_eq_rhs Q B A φ] at hb
      exact hb
    have hdist := (lt_div_iff₀ (by positivity : 0 < C+1)).mp
      (hu u (hs h') s (hs h) (lt_of_lt_of_le hd (min_le_right _ _)))
    have hh := (pairing_diff (θ u) (θ s) (g s)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)) dist_nonneg)
    change _ ≤ dist (θ u) (θ s) * C at hh
    have hh' := hl s (hs h) u (hs h') (lt_of_lt_of_le hd (min_le_left _ _))
    unfold J
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith [show 0 ≤ dist (θ u) (θ s) from dist_nonneg])

end Window
end
end LSV.Interval
