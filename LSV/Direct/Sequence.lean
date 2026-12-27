/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.FullRank

/-!
# Restrictions of the global moment solutions to shrinking positive slabs
-/

/-! ## Data on the positive slabs -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {φ : ℕ → PlaneTest d} {L : ℝ}

def planePrefix (φ : ℕ → PlaneTest d) (n : ℕ) (i : Fin (n+1)) := φ i.val

structure PlaneSequence (P : Potential d) (μ : ProbabilityMeasure (ℝ × ℝ))
    (Q : ℝ → ProbabilityMeasure ℝ) (φ : ℕ → PlaneTest d) (L : ℝ) where
  W : (n : ℕ) → Window P (Fin (n+1))
  θ : (n : ℕ) → ℝ → Fin (n+1) → ℝ
  tests : ∀ n, (W n).test = (fun i => (planePrefix φ n i).bounded)
  weight : ∀ n, (W n).L = L
  small : ∀ n, (W n).τ < penalty n
  continuous : ∀ n, Continuous (θ n)
  initial : ∀ n, ((W n).family (W n).τ).energy (Q (W n).τ) (penalty n) (θ n (W n).τ) ≤
    L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + penalty n
  m₀ : (n : ℕ) → Fin (n+1) → ℝ
  near : ∀ n, ‖m₀ n - planeInitial μ (planePrefix φ n)‖ ≤ penalty n
  integrable : ∀ n, IntegrableOn
    (fun s => (W n).planeRhs Q (planePrefix φ n) s (θ n s)) (Icc (W n).τ d.T)
  moments : ∀ n, ∀ t ∈ Icc (W n).τ d.T,
    corrected (((W n).family t).raw (Q t)) (penalty n) (θ n t) =
      m₀ n +
        ∫ s in Ioc (W n).τ t, (W n).planeRhs Q (planePrefix φ n) s (θ n s)

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

theorem starts : Tendsto (fun n => (S.W n).τ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds penalty_tends
    (fun n => (S.W n).hτ.1.le) (fun n => (S.small n).le)

def density (n : ℕ) := (S.W n).joint q (S.θ n)

theorem measurable (n : ℕ) : Measurable (S.density q n) :=
  (S.W n).joint_measurable q (S.θ n) (S.continuous n)

theorem integrable_density (n : ℕ) : Integrable (S.density q n) d.cylinder :=
  (S.W n).joint_integrable q (S.θ n) (S.continuous n)

theorem nonnegative (n : ℕ) (z : Cylinder) : 0 ≤ S.density q n z :=
  (S.W n).joint_nonneg q (S.θ n) z

theorem eventually_calibrated (t : ℝ) (ht : t ∈ Ioc 0 d.T) :
    ∀ᶠ n in atTop, (d.sliceLaw (S.density q n) t).map Prod.fst = (Q t : Measure ℝ) ∧
      ∀ x, d.marginal (S.density q n) (t,x) = q.q (t,x) := by
  filter_upwards [S.starts.eventually (gt_mem_nhds ht.1)] with n hn
  have hw : t ∈ Icc (S.W n).τ d.T := ⟨hn.le,ht.2⟩
  exact ⟨((S.W n).joint_slice q (S.θ n) (S.continuous n) hw).2.2,
    (S.W n).joint_marginal q (S.θ n) hw⟩

theorem density_limit (σ : ℕ → ℕ) (p : Cylinder → ℝ) (hi : Integrable p d.cylinder)
    (hs : Tendsto (fun n => ∫ z, |S.density q (σ n) z - p z| ∂d.cylinder) atTop (𝓝 0))
    (hb : ∃ K : ℝ, ∀ n, Integrable
      (fun z => weightR P z * S.density q (σ n) z) d.cylinder ∧
      (∫ z, weightR P z * S.density q (σ n) z ∂d.cylinder) ≤ K) :
    DensityLimit P (fun n => S.density q (σ n)) p :=
  ⟨⟨hi,fun _ => S.integrable_density q _,hs⟩,
    fun _ => ae_of_all _ (S.nonnegative q _),hb⟩

end PlaneSequence
end
end LSV.Interval

/-! ## Moment error from the penalty and initial slab -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {φ : ℕ → PlaneTest d} {L : ℝ}

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L)

def energy (n : ℕ) (s : ℝ) :=
  ((S.W n).family s).energy (Q s) (penalty n) (S.θ n s)

def velocity (n : ℕ) (i : Fin (n+1)) (s : ℝ) :=
  (S.W n).planeRhs Q (planePrefix φ n) s (S.θ n s) i

theorem velocity_integrable (n : ℕ) (i : Fin (n+1)) :
    IntegrableOn (S.velocity n i) (Icc (S.W n).τ d.T) :=
  (ContinuousLinearMap.proj i : (Fin (n+1) → ℝ) →L[ℝ] ℝ).integrable_comp (S.integrable n)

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

theorem balance (n : ℕ) (i : Fin (n+1)) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) :
    S.observed q n i t + penalty n * S.θ n t i =
      S.m₀ n i + ∫ s in Ioc (S.W n).τ t, S.velocity n i s := by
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
  have hhη := half_pos hη
  filter_upwards [hlim.eventually (gt_mem_nhds (sq_pos_of_pos hhη)),
    penalty_tends.eventually (gt_mem_nhds hhη)] with n hn hn'
  intro i t ht
  have hh := (S.correction_sq n i t).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add_left (hM n t ht) _) (by norm_num : (0:ℝ) ≤ 2))
      (penalty_pos n).le) hn)
  have ha := (sq_lt_sq.mp hh).trans_eq (abs_of_pos hhη)
  have he : |S.m₀ n i - (∫ z, (φ i.val).φ z ∂(μ : Measure (ℝ × ℝ)))| < η/2 :=
    ((norm_le_pi_norm (S.m₀ n - planeInitial μ (planePrefix φ n)) i).trans (S.near n)).trans_lt hn'
  unfold predicted
  rw [abs_lt] at ha he ⊢
  constructor <;> linarith [S.balance q n i ht]

end PlaneSequence
end
end LSV.Interval

/-! ## Energy balance along the selected curves -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {φ : ℕ → PlaneTest d} {L : ℝ}

namespace PlaneSequence
variable {Q : ℝ → ProbabilityMeasure ℝ}

def energyRate (S : PlaneSequence P μ Q φ L) (n : ℕ) (s : ℝ) :=
  (S.W n).planePower Q (planePrefix φ n) ((S.W n).frozenRate Q) s (S.θ n s)

def EnergyBalance (S : PlaneSequence P μ Q φ L) : Prop :=
  ∀ n, IntegrableOn (S.energyRate n) (Icc (S.W n).τ d.T) ∧
    (∀ t ∈ Icc (S.W n).τ d.T, S.energy n t - S.energy n (S.W n).τ =
      ∫ s in Ioc (S.W n).τ t, S.energyRate n s) ∧
    AbsolutelyContinuousOnInterval (S.energy n) (S.W n).τ d.T ∧
    ∀ᵐ t ∂volume.restrict (Icc (S.W n).τ d.T),
      HasDerivAt (S.energy n) (S.energyRate n t) t

end PlaneSequence

end
end LSV.Interval
