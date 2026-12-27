/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FrozenPotential
import LSV.Interval.MomentControl

/-!
# Calibrated Galerkin approximations with the genuine energy balance

Only the model data and the joint initial law are required. The same
scalar realization works for every sequence of interior tests and
every positive potential weight. The balance is exact on the entire
window. Its rate does not involve the derivative of the parameter.
This is a finite-dimensional result.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {φ : ℕ → InteriorTest d} {L : ℝ}

theorem integral_balance_regular {a b : ℝ} (hab : a ≤ b) {F g : ℝ → ℝ}
    (hi : IntegrableOn g (Icc a b))
    (he : ∀ t ∈ Icc a b, F t - F a = ∫ s in Ioc a t, g s) :
    AbsolutelyContinuousOnInterval F a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt F (g t) t := by
  have hh : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hi.mono_set Ioc_subset_Icc_self)
  have he' (t : ℝ) (ht : t ∈ Icc a b) : F t = F a + ∫ s in a..t, g s := by
    rw [intervalIntegral.integral_of_le ht.1,← he _ ht]
    ring
  constructor
  · have hc := hh.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
    have hc' : AbsolutelyContinuousOnInterval (fun t => F a + ∫ s in a..t, g s) a b := by
      simpa only [AbsolutelyContinuousOnInterval,dist_add_left] using hc
    apply hc'.congr
    rw [uIcc_of_le hab]
    exact fun _ ht => (he' _ ht).symm
  · rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a) (b := b))]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hh.ae_hasDerivAt_integral]
      with t ht hd
    have hu : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self ht
    apply ((hd hu a left_mem_uIcc).const_add (F a)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact he' _ hs

namespace Approximation
variable {Q : ℝ → ProbabilityMeasure ℝ}

def energyRate (S : Approximation P μ Q φ L) (n : ℕ) (s : ℝ) :=
  (S.W n).power Q (prefixTests φ n) ((S.W n).frozenRate Q) s (S.θ n s)

def EnergyBalance (S : Approximation P μ Q φ L) : Prop :=
  ∀ n, IntegrableOn (S.energyRate n) (Icc (S.W n).τ d.T) ∧
    (∀ t ∈ Icc (S.W n).τ d.T, S.energy n t - S.energy n (S.W n).τ =
      ∫ s in Ioc (S.W n).τ t, S.energyRate n s) ∧
    AbsolutelyContinuousOnInterval (S.energy n) (S.W n).τ d.T ∧
    ∀ᵐ t ∂volume.restrict (Icc (S.W n).τ d.T),
      HasDerivAt (S.energy n) (S.energyRate n t) t

theorem energy_balance (Z : ScalarRealization A μ) (S : Approximation P μ Z.Q φ L)
    (B : Bounds P D) : S.EnergyBalance := by
  intro n
  let W := S.W n
  let f := prefixTests φ n
  obtain ⟨hc,hg⟩ := W.control f (S.tests n)
  obtain ⟨hi,he⟩ := W.energy_evolution Z.Q B A f (initialTest μ f)
    (penalty_pos n) (S.θ n) (S.continuous n) (S.integrable n) (S.moments n)
    (W.frozenRate Z.Q)
    (fun v => ⟨W.frozenRate_integrable Z hc hg (v := fun _ => v) continuous_const,
      W.frozen_increment Z f (S.tests n) v⟩)
    (W.frozenRate_integrable Z hc hg (S.continuous n))
    (W.frozenRate_diagonal Z hc hg (S.continuous n))
  exact ⟨hi,he,integral_balance_regular W.hτ.2 (F := S.energy n) hi he⟩

end Approximation

theorem calibrated_galerkin_existence (H : Target d) (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    ∃ Z : ScalarRealization H μ, ∀ φ : ℕ → InteriorTest d, ∀ L > 0,
      ∃ S : Approximation P μ Z.Q φ L, S.EnergyBalance := by
  obtain ⟨Z,hZ⟩ := calibrated_finite_existence H B μ hμ
  refine ⟨Z,fun φ _ hL => ?_⟩
  obtain ⟨S⟩ := hZ.sequence φ hL
  exact ⟨S,S.energy_balance Z B⟩

end
end LSV.Interval
