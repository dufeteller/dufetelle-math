/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FiniteDensity
import LSV.Interval.PathSystems
import LSV.Interval.EnergyEvolution

/-!
# One sequence of finite approximations

The sequence of tests and the potential weight can be chosen after the
scalar law is fixed. Exact calibration survives any strictly increasing
extraction, without hypotheses on the conditional moment of a limit.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {Q : ℝ → ProbabilityMeasure ℝ}
  {φ : ℕ → InteriorTest d} {L : ℝ}

def penalty (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

theorem penalty_pos (n : ℕ) : 0 < penalty n := by unfold penalty; positivity

theorem penalty_tends : Tendsto penalty atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def prefixTests (φ : ℕ → InteriorTest d) (n : ℕ) (i : Fin (n+1)) := φ i.val

structure Approximation (P : Potential d) (μ : ProbabilityMeasure (ℝ × ℝ))
    (Q : ℝ → ProbabilityMeasure ℝ) (φ : ℕ → InteriorTest d) (L : ℝ) where
  W : (n : ℕ) → Window P (Fin (n+1))
  θ : (n : ℕ) → ℝ → Fin (n+1) → ℝ
  tests : ∀ n, (W n).test = (fun i => (prefixTests φ n i).bounded)
  weight : ∀ n, (W n).L = L
  small : ∀ n, (W n).τ < penalty n
  continuous : ∀ n, Continuous (θ n)
  initial : ∀ n, ((W n).family (W n).τ).energy (Q (W n).τ) (penalty n) (θ n (W n).τ) ≤
    L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + penalty n
  integrable : ∀ n, IntegrableOn
    (fun s => (W n).rhs Q (prefixTests φ n) s (θ n s)) (Icc (W n).τ d.T)
  moments : ∀ n, ∀ t ∈ Icc (W n).τ d.T,
    corrected (((W n).family t).raw (Q t)) (penalty n) (θ n t) =
      initialTest μ (prefixTests φ n) +
        ∫ s in Ioc (W n).τ t, (W n).rhs Q (prefixTests φ n) s (θ n s)

theorem AllFiniteSystems.sequence (H : AllFiniteSystems P μ Q)
    (φ : ℕ → InteriorTest d) {L : ℝ} (hL : 0 < L) :
    Nonempty (Approximation P μ Q φ L) := by
  have h (n : ℕ) := H _ (prefixTests φ n) L (penalty n) (penalty n) (penalty n)
    hL (penalty_pos n) (penalty_pos n) (penalty_pos n)
  choose W θ hw hL' hτ hc he hi hm using h
  exact ⟨⟨W,θ,hw,hL',hτ,hc,he,hi,hm⟩⟩

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)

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

/-- Only the weighted estimate and L¹ convergence are still needed to
invoke the nonlinear flux theorem for a subsequence. -/
theorem density_limit (σ : ℕ → ℕ) (p : Cylinder → ℝ) (hi : Integrable p d.cylinder)
    (hs : Tendsto (fun n => ∫ z, |S.density q (σ n) z - p z| ∂d.cylinder) atTop (𝓝 0))
    (hb : ∃ K : ℝ, ∀ n, Integrable
      (fun z => weightR P z * S.density q (σ n) z) d.cylinder ∧
      (∫ z, weightR P z * S.density q (σ n) z ∂d.cylinder) ≤ K) :
    DensityLimit P (fun n => S.density q (σ n)) p :=
  ⟨⟨hi,fun _ => S.integrable_density q _,hs⟩,
    fun _ => ae_of_all _ (S.nonnegative q _),hb⟩

theorem limit_calibration {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    {p : Cylinder → ℝ} (H : DensityLimit P (fun n => S.density q (σ n)) p)
    (hp : Measurable p) (C : ℝ → ProbabilityMeasure (ℝ × ℝ))
    (hc : ContinuousOn C (Icc 0 d.T)) (hQ : ContinuousOn Q (Icc 0 d.T))
    (hlaw : ∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = d.sliceLaw p t) :
    ∀ t ∈ Icc 0 d.T, (C t).map Prod.fst = Q t := by
  refine H.all_maturities hp q.q ?_ C Q hc hQ hlaw ?_
  · rw [d.base_eq]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae d.ae_clock] with w hw
    exact hσ.eventually ((S.eventually_calibrated q w.1 hw).mono fun _ h => h.2 w.2)
  · exact d.ae_clock.mono fun t ht => (q.law t ht).symm

end Approximation
end
end LSV.Interval
