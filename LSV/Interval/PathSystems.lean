/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FiniteExistence
import LSV.ScalarPathMarginalCurve

/-!
# A single scalar law for all finite systems

The scalar process need not be realized together with the original
two-dimensional initial variable. Only their initial price laws agree.
All choices of tests and penalties use the same scalar law.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}

def AllFiniteSystems (P : Potential d) (μ : ProbabilityMeasure (ℝ × ℝ))
    (Q : ℝ → ProbabilityMeasure ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (φ : ι → InteriorTest d) (L ε δ γ : ℝ),
    0 < L → 0 < ε → 0 < δ → 0 < γ →
    ∃ (W : Window P ι) (θ : ℝ → ι → ℝ),
      W.test = (fun i => (φ i).bounded) ∧ W.L = L ∧ W.τ < γ ∧ Continuous θ ∧
      (W.family W.τ).energy (Q W.τ) ε (θ W.τ) ≤
        L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + δ ∧
      IntegrableOn (fun s => W.rhs Q φ s (θ s)) (Icc W.τ d.T) ∧
      ∀ t ∈ Icc W.τ d.T, corrected ((W.family t).raw (Q t)) ε (θ t) =
        initialTest μ φ + ∫ s in Ioc W.τ t, W.rhs Q φ s (θ s)

theorem path_finite_systems (B : Bounds P D) (A : Target d)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ)
    (ν : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (h₀ : scalarPathMarginal d.T d.T_pos.le ν 0 = μ.map Prod.fst) :
    AllFiniteSystems P μ (scalarPathMarginal d.T d.T_pos.le ν) := by
  let Z := fun t (z : C(Icc (0:ℝ) d.T,ℝ)) => z (scalarTimeClamp d.T d.T_pos.le t)
  have hZ : Measurable (Function.uncurry Z) := by
    unfold Function.uncurry Z
    fun_prop
  have hc : ∀ z, Continuous (fun t => Z t z) :=
    fun z => z.continuous.comp (scalarTimeClamp _ _).continuous
  intro ι _ φ L ε δ γ hL hε hδ hγ
  apply finite_calibrated_system B A μ hμ (ν : Measure _) _ Z hZ hc _ _ φ hL hε hδ hγ
  · intro s
    rfl
  · rw [h₀]
    rfl

end
end LSV.Interval
