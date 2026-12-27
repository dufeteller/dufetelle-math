/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.GeneratorIdentity
import LSV.Interval.FiniteDynamics

/-!
# Existence for each finite calibrated moment system

Starting from any given scalar process with the prescribed initial
marginal, the theorem constructs a positive starting time and a continuous
parameter curve. The generator is the genuine calibrated expression on
the physical interval. All corrected test moments are prescribed from
the original joint law and the initial free energy is bounded.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type*} [Fintype ι]

namespace Window

variable (W : Window P ι) (Q : ℝ → ProbabilityMeasure ℝ)

def rhs (φ : ι → InteriorTest d) (s : ℝ) (θ : ι → ℝ) (i : ι) :=
  ∫ x, ∫ y, ((W.family s).fibre θ x).action (φ i) x y
    ∂((W.family s).fibre θ x).law ∂(Q s : Measure ℝ)

theorem generator_eq_rhs (B : Bounds P D) (A : Target d) (φ : ι → InteriorTest d) :
    W.generator Q (fun i => (φ i).columns B A) = W.rhs Q φ := by
  funext s θ i
  exact (W.generator_action Q B A φ s θ i).2

end Window

def initialTest (μ : ProbabilityMeasure (ℝ × ℝ)) (φ : ι → InteriorTest d) (i : ι) :=
  ∫ z, (φ i).φ z ∂(μ : Measure (ℝ × ℝ))

/-- The window and the entire parameter curve are outputs. No finite
solution, inverse, score, cutoff, density or estimate on the price is
assumed. This result is still conditional on the scalar process. -/
theorem finite_calibrated_system (B : Bounds P D) (A : Target d)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Q : ℝ → ProbabilityMeasure ℝ) (Z : ℝ → Ω → ℝ)
    (hZ : Measurable (Function.uncurry Z)) (hc : ∀ ω, Continuous (fun t => Z t ω))
    (hQ : ∀ s, ν.map (Z s) = (Q s : Measure ℝ))
    (h₀ : (Q 0 : Measure ℝ) = (μ : Measure (ℝ × ℝ)).fst)
    (φ : ι → InteriorTest d) {L ε δ γ : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hδ : 0 < δ) (hγ : 0 < γ) :
    ∃ (W : Window P ι) (θ : ℝ → ι → ℝ),
      W.test = (fun i => (φ i).bounded) ∧ W.L = L ∧ W.τ < γ ∧ Continuous θ ∧
      (W.family W.τ).energy (Q W.τ) ε (θ W.τ) ≤
        L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + δ ∧
      IntegrableOn (fun s => W.rhs Q φ s (θ s)) (Icc W.τ d.T) ∧
      ∀ t ∈ Icc W.τ d.T, corrected ((W.family t).raw (Q t)) ε (θ t) =
        initialTest μ φ + ∫ s in Ioc W.τ t, W.rhs Q φ s (θ s) := by
  let S : Start P ι := {
    test := fun i => (φ i).bounded
    L := L
    hL := hL
    t := fun n => d.T * (1 / ((n:ℝ) + 1))
    ht := by
      intro n
      have ht := d.T_pos
      refine ⟨by positivity, mul_le_of_le_one_right ht.le ?_⟩
      exact (div_le_iff₀ (by positivity)).mpr (by simp)
    tends := by
      simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul d.T
  }
  have h := S.finite_system B μ hμ hε ν Q Z hZ hc hQ h₀
    (fun i => (φ i).columns B A) hδ
  obtain ⟨n,⟨θ,hθ,he,hi,hsol⟩,hn⟩ := (h.and (S.tends.eventually (gt_mem_nhds hγ))).exists
  rw [(S.window n).generator_eq_rhs Q B A φ] at hi hsol
  refine ⟨S.window n,θ,rfl,rfl,hn,hθ,?_,hi,hsol⟩
  rw [← S.starting_family] at he
  exact he

end
end LSV.Interval
