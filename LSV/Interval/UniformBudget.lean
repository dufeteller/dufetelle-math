/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.GalerkinExistence
import LSV.Interval.WeightedDensity
import LSV.Interval.Discount
import LSV.Interval.WeakRate

/-!
# Consequences of the local dissipation inequality

The integrated weight bound and the energy bound required for passage
to the limit follow together, with the same constant. This module
isolates the remaining pointwise-in-time estimate. It is not assumed
by the existence theorem at finite rank.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {φ : ℕ → InteriorTest d} {L : ℝ}

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)

def confinement (n : ℕ) := d.total (fun z => weightR P z * S.density q n z)

theorem weighted (n : ℕ) :
    Integrable (fun z => weightR P z * S.density q n z) d.cylinder :=
  (S.W n).weighted_integrable q (S.continuous n)

theorem confinement_nonneg (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 d.T) :
    0 ≤ S.confinement q n s := by
  apply integral_nonneg
  intro x
  exact integral_nonneg_of_ae (d.ae_factor.mono fun y hy =>
    mul_nonneg (P.R_pos hs hy).le (S.nonnegative q _ _))

theorem confinement_integral (n : ℕ) :
    (∫ s in Ioc (S.W n).τ d.T, S.confinement q n s) =
      ∫ z, weightR P z * S.density q n z ∂d.cylinder := by
  have hi := S.weighted q n
  have hi' := hi.integral_prod_left
  rw [integral_prod _ hi]
  rw [d.base_eq] at hi' ⊢
  rw [integral_prod _ hi',← setIntegral_congr_set (Ioc_ae_eq_Icc (a := (S.W n).τ) (b := d.T)).symm]
  change (∫ s in Icc (S.W n).τ d.T, S.confinement q n s) = ∫ s in Icc 0 d.T, S.confinement q n s
  have hs : Icc (S.W n).τ d.T ⊆ Icc 0 d.T := Icc_subset_Icc_left (S.W n).hτ.1.le
  rw [← inter_eq_self_of_subset_right hs,← setIntegral_indicator measurableSet_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  by_cases h : s ∈ Icc (S.W n).τ d.T
  · exact indicator_of_mem h _
  · simp [indicator,h,confinement,Model.total,density,Window.joint]

theorem corrected_lower (n : ℕ) (s : ℝ) : 0 ≤ S.energy n s + offset P L := by
  have he := (S.W n).lower (S.θ n) (S.continuous n) s (penalty n) (Q s)
  have hc : 0 ≤ (∫ x, (S.W n).meanCost (S.θ n) s x ∂(Q s : Measure ℝ)) :=
    integral_nonneg fun x => ((S.W n).state (S.θ n) (s,x)).cost_nonneg
  have hl := (S.W n).hL
  have hp := penalty_pos n
  have h := le_trans (by positivity) he
  rw [S.weight n] at h
  exact h

def RateBound (k : ℝ) : Prop :=
  ∀ n, ∀ᵐ s ∂volume.restrict (Icc (S.W n).τ d.T),
    S.energyRate n s + S.confinement q n s ≤ k * (S.energy n s + offset P L)

theorem uniform_budget (he : S.EnergyBalance) {k : ℝ} (hk : 0 ≤ k) (h : S.RateBound q k) :
    ∃ C : ℝ, ∀ n,
      (∀ s ∈ Icc (S.W n).τ d.T, S.energy n s + offset P L ≤ C) ∧
      (∫ z, weightR P z * S.density q n z ∂d.cylinder) ≤ C := by
  let M := L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + 1 + offset P L
  refine ⟨exp (k*d.T)*M,fun n => ?_⟩
  let a := (S.W n).τ
  have ha := (S.W n).hτ
  have hs : Icc a d.T ⊆ Icc 0 d.T := Icc_subset_Icc_left ha.1.le
  have hi : IntegrableOn (S.confinement q n) (Icc a d.T) :=
    (d.total_integrable (S.weighted q n)).mono_set hs
  have hg : ∀ᵐ s ∂volume.restrict (Icc a d.T), 0 ≤ S.confinement q n s :=
    (ae_restrict_mem measurableSet_Icc).mono fun s h' => S.confinement_nonneg q n s (hs h')
  have hc : AbsolutelyContinuousOnInterval (fun s => S.energy n s + offset P L) a d.T := by
    simpa only [AbsolutelyContinuousOnInterval,dist_add_right] using (he n).2.2.1
  have hd := (he n).2.2.2.mono fun s h' => h'.add_const (offset P L)
  have hh := discounted_bound ha.1.le ha.2 hk hc hd (fun t _ => S.corrected_lower n t)
    hi hg (h n)
  have h₀ : S.energy n a + offset P L ≤ M := by
    have hp : penalty n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
    exact add_le_add_left ((S.initial n).trans (add_le_add_right hp _)) _
  have hu := mul_le_mul_of_nonneg_left h₀ (exp_pos (k*d.T)).le
  constructor
  · intro s h'
    have hsub : Ioc a s ⊆ Icc a d.T := fun _ hx => ⟨hx.1.le,hx.2.trans h'.2⟩
    have hpos := integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hg)
    exact (le_add_of_nonneg_right hpos).trans ((hh s h').trans hu)
  · rw [← S.confinement_integral q n]
    exact (le_add_of_nonneg_left (S.corrected_lower n d.T)).trans
      ((hh d.T (right_mem_Icc.mpr ha.2)).trans hu)

theorem limit_of_strong (he : S.EnergyBalance) {k : ℝ} (hk : 0 ≤ k) (h : S.RateBound q k)
    (σ : ℕ → ℕ) (p : Cylinder → ℝ) (hi : Integrable p d.cylinder)
    (hs : Tendsto (fun n => ∫ z, |S.density q (σ n) z - p z| ∂d.cylinder) atTop (𝓝 0)) :
    DensityLimit P (fun n => S.density q (σ n)) p ∧
      ∃ M : ℝ, ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M := by
  obtain ⟨C,hC⟩ := S.uniform_budget q he hk h
  exact ⟨S.density_limit q σ p hi hs ⟨C,fun n => ⟨S.weighted q _,(hC (σ n)).2⟩⟩,
    C - offset P L,fun n t ht => le_sub_iff_add_le.mpr ((hC n).1 t ht)⟩

end Approximation
end
end LSV.Interval
