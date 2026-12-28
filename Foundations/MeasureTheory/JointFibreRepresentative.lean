/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecificLimits.Normed

/-! Joint representatives of strongly measurable maps into `Lp`. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology
set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure β} {p : ℝ≥0∞}

/-- Measurable indices into a fixed sequence can be evaluated jointly. -/
private theorem stronglyMeasurable_fibre_choice [CompleteSpace E]
    (v : ℕ → Lp E p μ) {k : α → ℕ} (hk : Measurable k) :
    StronglyMeasurable (fun z : α × β => v (k z.1) z.2) := by
  have h : StronglyMeasurable (fun z : α × β =>
      ∑' i : ℕ, if k z.1 = i then v i z.2 else 0) := by
    refine StronglyMeasurable.tsum (fun i => ?_)
    exact StronglyMeasurable.ite ((hk.comp measurable_fst) (measurableSet_singleton i))
      ((Lp.stronglyMeasurable (v i)).comp_measurable measurable_snd) stronglyMeasurable_const
  simpa only [tsum_ite_eq'] using h

variable [Fact (1 ≤ p)]

/-- Geometric approximation in the fibre norm yields convergence almost everywhere. -/
private theorem ae_tendsto_fibre_of_dist (v : ℕ → Lp E p μ) (u : Lp E p μ)
    (h : ∀ n : ℕ, dist (v n) u < (1/2 : ℝ)^n) :
    ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (u x)) := by
  have hs : Summable (fun n => ‖v n - u‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by rw [← dist_eq_norm]; exact (h n).le) summable_geometric_two
  have he : ∑' n, eLpNorm (fun x => v n x - u x) p μ ≠ ∞ := by
    have eq (n : ℕ) : eLpNorm (fun x => v n x - u x) p μ = ‖v n - u‖ₑ :=
      (eLpNorm_congr_ae (Lp.coeFn_sub (v n) u).symm).trans (Lp.enorm_def _).symm
    simp_rw [eq]
    exact tsum_enorm_ne_top_iff_summable_norm.mpr hs
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (Fact.out : 1 ≤ p) he] with x hx
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hx.tendsto_atTop_zero

/-- No separability of the measure or of the Banach target is needed. The chosen
representative agrees with the prescribed fibre almost everywhere for *each* parameter. -/
theorem exists_stronglyMeasurable_jointRepresentative [CompleteSpace E]
    {u : α → Lp E p μ} (hu : StronglyMeasurable u) :
    ∃ g : α × β → E, StronglyMeasurable g ∧ ∀ t, (fun x => g (t,x)) =ᵐ[μ] u t := by
  classical
  obtain ⟨s, hs, hu'⟩ := hu.isSeparable_range
  obtain ⟨v,hv⟩ := (hs.insert 0).exists_eq_range (insert_nonempty _ _)
  have ex (n : ℕ) (t : α) : ∃ i, dist (v i) (u t) < (1/2 : ℝ)^n := by
    have ht : u t ∈ closure (range v) := by
      rw [← hv]
      exact closure_mono (subset_insert _ _) (hu' (mem_range_self t))
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp ht ((1/2 : ℝ)^n) (by positivity)
    exact ⟨i, by rwa [dist_comm]⟩
  let k (n : ℕ) (t : α) := Nat.find (ex n t)
  have hk (n : ℕ) : Measurable (k n) :=
    measurable_find (ex n) (fun i => measurableSet_lt
      (stronglyMeasurable_const.dist hu).measurable measurable_const)
  let f (n : ℕ) (z : α × β) := v (k n z.1) z.2
  have hf (n : ℕ) : StronglyMeasurable (f n) := stronglyMeasurable_fibre_choice v (hk n)
  refine ⟨fun z => limUnder atTop (fun n => f n z), StronglyMeasurable.limUnder hf, fun t => ?_⟩
  filter_upwards [ae_tendsto_fibre_of_dist (fun n => v (k n t)) (u t)
    (fun n => Nat.find_spec (ex n t))] with x hx
  exact hx.limUnder_eq

/-- A representative for a nested Bochner class, strongly measurable on the product. -/
theorem exists_jointFibreRepresentative [CompleteSpace E]
    {q : ℝ≥0∞} {τ : Measure α} (u : Lp (Lp E p μ) q τ) :
    ∃ g : α × β → E, StronglyMeasurable g ∧ ∀ᵐ t ∂τ, (fun x => g (t,x)) =ᵐ[μ] u t := by
  obtain ⟨g, hg, he⟩ := exists_stronglyMeasurable_jointRepresentative (Lp.stronglyMeasurable u)
  exact ⟨g, hg, Eventually.of_forall he⟩

end DufetelleMath.MeasureTheory
