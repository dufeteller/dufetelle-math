/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.FieldBounds
import LSV.Interval.MomentEvolution
import LSV.Interval.InitialCoupling

/-!
# Finite Galerkin equations on the full working interval

The scalar process supplies the price marginal. Each generator column
is decomposed against the physical, tilted and mixed fibre densities.
The three observables are bounded Borel functions on the physical domain.
The continuous parameter is recovered by the moment inverse.
-/

open MeasureTheory Set Real Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type*} [Fintype ι]
variable {Ω : Type*} [MeasurableSpace Ω]

namespace Window
variable (W : Window P ι) (Q : ℝ → ProbabilityMeasure ℝ)

theorem integrable_generator (B : Bounds P D) (ν : Measure Ω)
    [IsProbabilityMeasure ν] (Z : ℝ → Ω → ℝ)
    (hZ : Measurable (Function.uncurry Z))
    (hQ : ∀ s, ν.map (Z s) = (Q s : Measure ℝ))
    (k : ι → FluxKind → Observable d) (θ : ℝ → ι → ℝ) (hθ : Continuous θ) :
    IntegrableOn (fun s => W.generator Q k s (θ s)) (Icc W.τ d.T) := by
  have hm : Measurable (fun s => W.generator Q k s (θ s)) := by
    refine Measurable.of_eval fun i => ?_
    have h (j : FluxKind) := W.field_measurable Q ν Z hZ hQ j (k i j) hθ
    exact ((h .physical).add (h .calibrated)).add (h .mixed)
  exact Integrable.of_bound hm.aestronglyMeasurable ‖size k‖
    (ae_of_all _ fun s => W.generator_bound Q B k s (θ s))

/-- Solve the moment equation up to T, with no bound on the size of the
starting parameter assumed. -/
theorem evolution (B : Bounds P D) {ε : ℝ} (hε : 0 < ε) (ν : Measure Ω)
    [IsProbabilityMeasure ν] (Z : ℝ → Ω → ℝ)
    (hZ : Measurable (Function.uncurry Z)) (hc : ∀ ω, Continuous (fun t => Z t ω))
    (hQ : ∀ s, ν.map (Z s) = (Q s : Measure ℝ)) (k : ι → FluxKind → Observable d)
    (m₀ : ι → ℝ) :
    ∃ θ : ℝ → ι → ℝ, Continuous θ ∧
      corrected ((W.family W.τ).raw (Q W.τ)) ε (θ W.τ) = m₀ ∧
      IntegrableOn (fun s => W.generator Q k s (θ s)) (Icc W.τ d.T) ∧
      ∀ t ∈ Icc W.τ d.T, corrected ((W.family t).raw (Q t)) ε (θ t) =
        m₀ + ∫ s in Ioc W.τ t, W.generator Q k s (θ s) := by
  have hm (t : ℝ) : Measurable (Z t) := hZ.comp (measurable_const.prodMk measurable_id)
  have hr := W.radius_nonneg zero_le_one
  exact moment_evolution W.family Q W.hτ.2 hε (W.continuous_raw ν Q Z hm hc hQ)
    (W.generator Q k) (W.integrable_generator Q B ν Z hZ hQ k)
    (K := 4 * ‖size k‖ * W.radius 1) (by positivity)
    (fun s _ => W.generator_lipschitz Q B k s) m₀

end Window

namespace Start
variable (S : Start P ι)

def window (n : ℕ) : Window P ι where
  test := S.test
  L := S.L
  hL := S.hL
  τ := S.t n
  hτ := S.ht n

omit [Fintype ι] in
theorem starting_family (n : ℕ) : (S.window n).family (S.t n) = S.stage n := by
  have h : (S.window n).time (S.t n) = S.t n :=
    (S.window n).time_eq ⟨le_rfl,(S.ht n).2⟩
  simp only [Window.family,h]
  rfl

/-- At fixed rank, every sufficiently late index of the sequence of
starting times gives a solution with the prescribed original moments and
a uniform initial energy bound. This statement concerns the finite system,
not the limiting stochastic equation. -/
theorem finite_system (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) {ε : ℝ} (hε : 0 < ε)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (Q : ℝ → ProbabilityMeasure ℝ)
    (Z : ℝ → Ω → ℝ) (hZ : Measurable (Function.uncurry Z))
    (hc : ∀ ω, Continuous (fun s => Z s ω))
    (hQ : ∀ s, ν.map (Z s) = (Q s : Measure ℝ))
    (h₀ : (Q 0 : Measure ℝ) = (μ : Measure (ℝ × ℝ)).fst)
    (k : ι → FluxKind → Observable d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ θ : ℝ → ι → ℝ, Continuous θ ∧
      (S.stage n).energy (Q (S.t n)) ε (θ (S.t n)) ≤
        S.L * (∫ z, P.U (0,z.2) ∂(μ : Measure (ℝ × ℝ))) + δ ∧
      IntegrableOn (fun s => (S.window n).generator Q k s (θ s)) (Icc (S.t n) d.T) ∧
      ∀ t ∈ Icc (S.t n) d.T, corrected (((S.window n).family t).raw (Q t)) ε (θ t) =
        S.initial μ + ∫ s in Ioc (S.t n) t, (S.window n).generator Q k s (θ s) := by
  have hm (t : ℝ) : Measurable (Z t) := hZ.comp (measurable_const.prodMk measurable_id)
  have ht (ω : Ω) : Tendsto (fun n => Z (S.t n) ω) atTop (𝓝 (Z 0 ω)) :=
    ((hc ω).tendsto 0).comp S.tends
  have hi := S.direct_initialization μ hμ hε ν (Z 0) (hm 0) ((hQ 0).trans h₀)
    (fun n => Q (S.t n)) (fun n => Z (S.t n)) (fun n => hm _) (fun n => hQ _) ht hδ
  filter_upwards [hi] with n hn
  obtain ⟨u,hu,he⟩ := hn
  obtain ⟨θ,hθ,hc₀,hg,hsol⟩ := (S.window n).evolution Q B hε ν Z hZ hc hQ k (S.initial μ)
  change corrected (((S.window n).family (S.t n)).raw (Q (S.t n))) ε (θ (S.t n)) =
    S.initial μ at hc₀
  rw [S.starting_family n] at hc₀
  have heq : θ (S.t n) = u :=
    ((S.stage n).corrected_bijective (Q (S.t n)) hε).1 (hc₀.trans hu.symm)
  exact ⟨θ,hθ,by rw [heq]; exact he,hg,hsol⟩

end Start
end
end LSV.Interval
