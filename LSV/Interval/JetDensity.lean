/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.TestSeparation
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# A countable core for the interior equation

We remember the six continuous functions used in the generator and
their six supremum norms. The resulting range is second countable.
Convergence in this range gives pointwise convergence with a common
bound, which suffices for arbitrary integrable currents. No fixed
compact support or global bound on the coefficients is needed.
-/

open MeasureTheory Set Real Filter TopologicalSpace
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model}
namespace InteriorTest

def component (f : InteriorTest d) : Fin 6 → InteriorTest d :=
  ![f,f.dx,f.dy,f.dx.dx,f.dx.dy,f.dy.dy]

def jet (f : InteriorTest d) (i : Fin 6) : C(ℝ × ℝ,ℝ) × ℝ :=
  (⟨(f.component i).φ,(f.component i).φ.property.1.continuous⟩, ‖(f.component i).bounded‖)

def value (f : InteriorTest d) (ν : ProbabilityMeasure (ℝ × ℝ)) :=
  ∫ z, f.φ z ∂(ν : Measure (ℝ × ℝ))

theorem continuous_value (f : InteriorTest d) : Continuous f.value :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction f.bounded

def Core (φ : ℕ → InteriorTest d) : Prop :=
  ∀ f : InteriorTest d, ∃ r : ℕ → ℕ,
    Tendsto (fun n => (φ (r n)).jet) atTop (𝓝 f.jet)

theorem exists_core (d : Model) : ∃ φ : ℕ → InteriorTest d, Core φ := by
  let f₀ : InteriorTest d := ⟨0,by
    change ∀ z ∈ tsupport (0 : ℝ × ℝ → ℝ), z.2 ∈ d.I
    simp⟩
  let J := range (jet (d := d))
  have : Nonempty J := ⟨⟨f₀.jet, f₀,rfl⟩⟩
  obtain ⟨v,hv⟩ := exists_dense_seq J
  choose φ hφ using fun n => (v n).property
  refine ⟨φ, fun f => ?_⟩
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (hv ⟨f.jet,f,rfl⟩)
  choose r hr using hu
  refine ⟨r,(tendsto_subtype_rng.mp hl).congr' (Eventually.of_forall fun n => ?_)⟩
  exact ((hφ (r n)).trans (congrArg Subtype.val (hr n))).symm

variable {f : InteriorTest d} {g : ℕ → InteriorTest d}
  (h : Tendsto (fun n => (g n).jet) atTop (𝓝 f.jet))

include h in
theorem component_tends (i : Fin 6) (z : ℝ × ℝ) :
    Tendsto (fun n => ((g n).component i).φ z) atTop (𝓝 ((f.component i).φ z)) := by
  have hc : Continuous (fun u : C(ℝ × ℝ,ℝ) => u z) := continuous_eval_const z
  exact (hc.tendsto _).comp ((continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp h i))

include h in
theorem component_bound (i : Fin 6) :
    ∃ C : ℝ, ∀ n z, ‖((g n).component i).φ z‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp h i)).bddAbove_range
  exact ⟨C, fun n z => (((g n).component i).bounded.norm_coe_le_norm z).trans (hC ⟨n,rfl⟩)⟩

include h in
theorem value_tends (ν : ProbabilityMeasure (ℝ × ℝ)) :
    Tendsto (fun n => (g n).value ν) atTop (𝓝 (f.value ν)) := by
  obtain ⟨C,hC⟩ := component_bound h 0
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (g n).φ.property.1.continuous.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hC n)) (ae_of_all _ (component_tends h 0))

theorem Core.separates {φ : ℕ → InteriorTest d} (hφ : Core φ) (P : Potential d)
    {μ ν : ProbabilityMeasure (ℝ × ℝ)} (hμ : d.Lives μ) (hν : d.Lives ν)
    (he : ∀ k, (φ k).value μ = (φ k).value ν) : μ = ν := by
  apply P.laws_eq hμ hν
  intro f
  obtain ⟨r,hr⟩ := hφ f
  exact tendsto_nhds_unique ((value_tends hr μ).congr'
    (Eventually.of_forall fun n => he (r n))) (value_tends hr ν)

end InteriorTest
end
end LSV.Interval
