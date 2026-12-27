/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.IntegralEvolution
import LSV.Interval.Projection

/-!
# Corrected moments as the evolving variables

This formulation solves for the moments and then recovers the finite
parameter by the global inverse. It only uses continuity of the raw
moments in time at fixed parameters. The generator is allowed to be
merely measurable in time.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {ι : Type*} [Fintype ι]
variable (A : ℝ → Family P ι) (Q : ℝ → ProbabilityMeasure ℝ)

/-- The time-dependent inverse is continuous along any continuous curve
of moment vectors. The estimate is made with the operator at the varying
time, evaluated on the fixed parameter at the base point. -/
theorem continuous_projection {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ θ, Continuous (fun t => (A t).raw (Q t) θ))
    {m : ℝ → ι → ℝ} (hm : Continuous m) :
    Continuous (fun t => (A t).project (Q t) ε (m t)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let θ := (A u).project (Q u) ε (m u)
  let r (t : ℝ) := corrected ((A t).raw (Q t)) ε θ
  let C := Real.sqrt (Fintype.card ι : ℝ) / ε
  have hr : Continuous r := by
    change Continuous (fun t => (A t).raw (Q t) θ + ε • θ)
    exact (hc θ).add continuous_const
  have he : r u = m u := (A u).project_spec (Q u) hε _
  have ht : Tendsto (fun t => C * ‖m t - r t‖) (𝓝 u) (𝓝 0) := by
    have hh := (((hm.sub hr).norm).tendsto u).const_mul C
    simpa only [Pi.sub_apply,he,sub_self,norm_zero,mul_zero] using hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) ht
  have h := ((A t).raw_monotone (Q t)).inverse_bound hε ((A t).project (Q t) ε (m t)) θ
  rwa [(A t).project_spec (Q t) hε] at h

/-- Solve the finite system for any generator satisfying the two
indicated estimates. The prescribed vector is attained at a, even
if the actual test functions are linearly dependent. -/
theorem moment_evolution {a b : ℝ} (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ θ, Continuous (fun t => (A t).raw (Q t) θ))
    (G : ℝ → (ι → ℝ) → ι → ℝ)
    (hi : ∀ θ : ℝ → ι → ℝ, Continuous θ →
      IntegrableOn (fun s => G s (θ s)) (Icc a b))
    {K : ℝ} (hK : 0 ≤ K) (hL : ∀ t ∈ Icc a b, ∀ θ ψ, ‖G t θ - G t ψ‖ ≤ K * ‖θ - ψ‖)
    (m₀ : ι → ℝ) :
    ∃ θ : ℝ → ι → ℝ, Continuous θ ∧
      corrected ((A a).raw (Q a)) ε (θ a) = m₀ ∧
      IntegrableOn (fun s => G s (θ s)) (Icc a b) ∧
      ∀ t ∈ Icc a b, corrected ((A t).raw (Q t)) ε (θ t) =
        m₀ + ∫ s in Ioc a t, G s (θ s) := by
  let F (t : ℝ) (m : ι → ℝ) := G t ((A t).project (Q t) ε m)
  let C := Real.sqrt (Fintype.card ι : ℝ) / ε
  have hC : 0 ≤ C := by unfold C; positivity
  have hF (t : ℝ) (ht : t ∈ Icc a b) (m n : ι → ℝ) :
      ‖F t m - F t n‖ ≤ K * C * ‖m - n‖ := by
    have hh := ((A t).project_lipschitz (Q t) hε).dist_le_mul m n
    rw [dist_eq_norm,dist_eq_norm] at hh
    rw [mul_assoc]
    exact (hL _ ht _ _).trans (mul_le_mul_of_nonneg_left hh hK)
  have he (m : ℝ → ι → ℝ) (hm : Continuous m) :
      IntegrableOn (fun s => F s (m s)) (Icc a b) :=
    hi _ (continuous_projection A Q hε hc hm)
  obtain ⟨m,hm,h₀,hg,hsol⟩ := integral_evolution hab F m₀ he (mul_nonneg hK hC) hF
  refine ⟨_,continuous_projection A Q hε hc hm,?_,hg,?_⟩
  · exact ((A a).project_spec (Q a) hε _).trans h₀
  · exact fun t ht => ((A t).project_spec (Q t) hε _).trans (hsol t ht)

end
end LSV.Interval
