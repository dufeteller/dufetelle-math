/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Approximation
import LSV.Interval.Coercivity

/-!
# True and corrected moments at finite rank

The error in each moment identity is controlled uniformly in the test
index by the square root of the penalty. The constant depends only on
the energy upper bound, the fixed potential weight and the horizon.
The velocity bound for a fixed test is independent of every other test.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {φ : ℕ → InteriorTest d} {L : ℝ}

def InteriorTest.speed (f : InteriorTest d) (B : Bounds P D) (A : Target d) :=
  (f.columns B A .physical).bound + (f.columns B A .calibrated).bound +
    (f.columns B A .mixed).bound

theorem Window.component_bound {ι : Type*} [Fintype ι] (W : Window P ι)
    (Q : ℝ → ProbabilityMeasure ℝ) (B : Bounds P D) (A : Target d)
    (f : ι → InteriorTest d) (s : ℝ) (v : ι → ℝ) (i : ι) :
    ‖W.rhs Q f s v i‖ ≤ (f i).speed B A := by
  rw [← W.generator_eq_rhs Q B A f]
  unfold generator InteriorTest.speed
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (W.field_bound Q B _ _ _ _) (W.field_bound Q B _ _ _ _)))
    (W.field_bound Q B _ _ _ _))

namespace Approximation
variable (S : Approximation P μ Q φ L)

def energy (n : ℕ) (s : ℝ) :=
  ((S.W n).family s).energy (Q s) (penalty n) (S.θ n s)

def velocity (n : ℕ) (i : Fin (n+1)) (s : ℝ) :=
  (S.W n).rhs Q (prefixTests φ n) s (S.θ n s) i

theorem velocity_integrable (n : ℕ) (i : Fin (n+1)) :
    IntegrableOn (S.velocity n i) (Icc (S.W n).τ d.T) :=
  (ContinuousLinearMap.proj i : (Fin (n+1) → ℝ) →L[ℝ] ℝ).integrable_comp (S.integrable n)

theorem velocity_bound (B : Bounds P D) (A : Target d)
    (n : ℕ) (i : Fin (n+1)) (s : ℝ) :
    ‖S.velocity n i s‖ ≤ (φ i.val).speed B A :=
  (S.W n).component_bound Q B A (prefixTests φ n) s (S.θ n s) i

theorem correction_sq (n : ℕ) (i : Fin (n+1)) (s : ℝ) :
    (penalty n * S.θ n s i)^2 ≤ penalty n * (2 * (S.energy n s + offset P L)) := by
  have he := (S.W n).lower (S.θ n) (S.continuous n) s (penalty n) (Q s)
  have hc : 0 ≤ (∫ x, (S.W n).meanCost (S.θ n) s x ∂(Q s : Measure ℝ)) :=
    integral_nonneg fun x => ((S.W n).state (S.θ n) (s,x)).cost_nonneg
  have hl := mul_nonneg (half_pos (S.W n).hL).le hc
  have hs : (S.θ n s i)^2 ≤ ∑ j, (S.θ n s j)^2 :=
    Finset.single_le_sum (f := fun j => (S.θ n s j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hm := mul_le_mul_of_nonneg_left hs (half_pos (penalty_pos n)).le
  have hh := (le_add_of_nonneg_left hl).trans he
  rw [S.weight n] at hh
  rw [mul_pow,sq (penalty n),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (penalty_pos n).le
  unfold energy
  linarith

variable (q : PriceDensity d.T Q)

def observed (n : ℕ) (i : Fin (n+1)) (t : ℝ) :=
  ∫ z, Model.slice (S.density q n) t z * (φ i.val).φ z ∂d.plane

def predicted (n : ℕ) (i : Fin (n+1)) (t : ℝ) :=
  (∫ z, (φ i.val).φ z ∂(μ : Measure (ℝ × ℝ))) + ∫ s in Ioc (S.W n).τ t, S.velocity n i s

theorem predicted_bound (B : Bounds P D) (A : Target d)
    (n : ℕ) (i : Fin (n+1)) {s t : ℝ} (hs : s ∈ Icc (S.W n).τ d.T)
    (ht : t ∈ Icc (S.W n).τ d.T) (hst : s ≤ t) :
    |S.predicted n i t - S.predicted n i s| ≤ (φ i.val).speed B A * (t-s) := by
  unfold predicted
  rw [add_sub_add_left_eq_sub,primitive_increment (S.velocity_integrable n i) hs ht hst,
    ← Real.norm_eq_abs]
  have hv := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc s t))
    (ae_of_all _ (S.velocity_bound B A n i))
  rwa [Measure.real,Measure.restrict_apply_univ, ← Measure.real,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hst)] at hv

theorem balance (n : ℕ) (i : Fin (n+1)) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) :
    S.observed q n i t + penalty n * S.θ n t i = S.predicted n i t := by
  have h := congrFun (S.moments n t ht) i
  have ho := (S.W n).joint_test q (S.θ n) ht (S.continuous n) i
  rw [S.tests n] at ho
  have hi := (S.integrable n).mono_set (show Ioc (S.W n).τ t ⊆ Icc (S.W n).τ d.T from
    fun _ hx => ⟨hx.1.le,hx.2.trans ht.2⟩)
  have hi' := (ContinuousLinearMap.proj i : (Fin (n+1) → ℝ) →L[ℝ] ℝ).integral_comp_comm hi
  simp only [ContinuousLinearMap.proj_apply] at hi'
  unfold corrected at h
  rw [← ho, Pi.add_apply, ← hi'] at h
  exact h

theorem balance_error {M : ℝ} (hM : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ i : Fin (n+1), ∀ t ∈ Icc (S.W n).τ d.T,
      |S.observed q n i t - S.predicted n i t| < η := by
  intro η hη
  have hlim : Tendsto (fun n => penalty n * (2 * (M + offset P L))) atTop (𝓝 0) := by
    simpa only [zero_mul] using penalty_tends.mul_const (2 * (M + offset P L))
  filter_upwards [hlim.eventually (gt_mem_nhds (sq_pos_of_pos hη))] with n hn
  intro i t ht
  have hh := (S.correction_sq n i t).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add_left (hM n t ht) _) (by norm_num : (0:ℝ) ≤ 2))
      (penalty_pos n).le) hn)
  rw [← S.balance q n i ht,sub_add_cancel_left,abs_neg]
  exact (sq_lt_sq.mp hh).trans_eq (abs_of_pos hη)

end Approximation
end
end LSV.Interval
