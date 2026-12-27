/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ChainAdjoint

/-!
# Convergence of the mass and source terms after space-time duality
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Chain
variable {a b c d t x y δ K L M : ℝ} {f g h u v : ℝ → ℝ}

open Flux (radius radius_pos radius_le)
variable {P Q B S E U F G R J ψ η : Field} {α β φ : ℝ → ℝ}


def mask (ψ : Field) (α : ℝ → ℝ) (t x z : ℝ) := ψ (t,x)*α z

structure Probe (a b c d K L : ℝ) (ψ : Field) (α : ℝ → ℝ) : Prop where
  mp : Measurable ψ
  ma : Measurable α
  test : ∀ᵐ t ∂spanTime c d, Mult a b K L (mask ψ α t)

structure Data (a b c d : ℝ) (P Q B : Field) : Prop where
  mp : Measurable P
  mq : Measurable Q
  ratios : ∀ᵐ t ∂spanTime c d, Ratio a b (row P t) (row Q t) (row B t)

def coeff (ψ : Field) (α : ℝ → ℝ) (P Q : Field) (n : ℕ) (z : ℝ × ℝ) :=
  ψ z * α (avg (radius n) (row P z.1) (row Q z.1) z.2)

def mass (ψ : Field) (α : ℝ → ℝ) (P Q U : Field) (n : ℕ) :=
  pair (scalarScaledBump (radius n)) (coeff ψ α P Q n) U

def flux (ψ : Field) (α : ℝ → ℝ) (P Q F : Field) (n : ℕ) :=
  pair (deriv (scalarScaledBump (radius n))) (coeff ψ α P Q n) F

def value (c d : ℝ) (ψ : Field) (α : ℝ → ℝ) (B U : Field) :=
  ∫ t, ∫ x, ψ (t,x)*α (B (t,x))*U (t,x) ∂volume ∂spanTime c d

def gradient (c d K : ℝ) (ψ : Field) (α : ℝ → ℝ) (B F : Field) :=
  ∫ t, ∫ x, deriv (fun z => ψ (t,z)*α (B (t,z))) x*F (t,x) ∂line K ∂spanTime c d

namespace Data
variable (H : Data a b c d P Q B) (V : Probe a b c d K L ψ α)
include H V

theorem commute {k : ℝ → ℝ} (n : ℕ) (hk : Measurable k) (ki : Integrable k)
    (hu : Measurable U) (hi : Integrable U (area c d)) :
    Integrable (pair k (coeff ψ α P Q n) U) (area c d) ∧
    ∀ᵐ t ∂spanTime c d, (∫ y, pair k (coeff ψ α P Q n) U (t,y)) =
      (∫ x, spread k (weight (mask ψ α t) (radius n) (row P t) (row Q t)) x*U (t,x)) := by
  have hm := (scalarScaledBump_smooth (radius n)).continuous.measurable
  apply adjoint (L := L) hk ki hu hi (V.mp.mul
    (V.ma.comp ((smear_meas hm H.mp).div (smear_meas hm H.mq))))
  filter_upwards [H.ratios,V.test] with t ht hv
  exact fun x => hv.bound x _ (ht.inside (radius_pos n) x)

theorem mass_limit (hu : Measurable U) (hi : Integrable U (area c d)) :
    (∀ n, Integrable (mass ψ α P Q U n) (area c d)) ∧
    Tendsto (fun n => ∫ z, mass ψ α P Q U n z ∂area c d) atTop
      (𝓝 (value c d ψ α B U)) := by
  have hh (n : ℕ) := H.commute V n (scalarScaledBump_smooth (radius n)).continuous.measurable
    (scalarScaledBump_integrable _ (radius_pos n)) hu hi
  refine ⟨fun n => (hh n).1,?_⟩
  have hw (n : ℕ) := integral_prod (mass ψ α P Q U n) (hh n).1
  simp_rw [hw]
  refine tendsto_integral_of_dominated_convergence (fun t => ∫ x, L*‖U (t,x)‖)
    (fun n => (hh n).1.integral_prod_left.aestronglyMeasurable)
    ((hi.norm.const_mul L).integral_prod_left) ?_ ?_
  · intro n
    filter_upwards [(hh n).2,H.ratios,V.test,hi.prod_right_ae] with t ht hr hv ht'
    unfold mass
    rw [ht]
    apply norm_integral_le_of_norm_le (ht'.norm.const_mul L)
    exact ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (average_bound (radius_pos n)
        (fun y _ => hv.bound _ _ (hr.inside (radius_pos n) y))) (norm_nonneg _)
  filter_upwards [ae_all_iff.mpr (fun n => (hh n).2),H.ratios,V.test,hi.prod_right_ae]
    with t ht hr hv ht'
  unfold mass
  simp_rw [ht]
  refine tendsto_integral_of_dominated_convergence (fun x => L*‖U (t,x)‖) ?_
    (ht'.norm.const_mul L) ?_ (ae_of_all _ fun x => (hr.approx_limit hv x).mul_const _)
  · intro n
    have hc := spread_cont (scalarScaledBump_smooth _) (V5.bump_compact (radius_pos n))
      (hr.integrable hv (radius_pos n))
    exact (hc.measurable.mul (row_meas hu t)).aestronglyMeasurable
  intro n
  exact ae_of_all _ fun x => by
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (average_bound (radius_pos n)
      (fun y _ => hv.bound _ _ (hr.inside (radius_pos n) y))) (norm_nonneg _)

end Data

end Chain

end
end LSV.Calibration.CIR
