/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.TestBalance

/-!
# Stability under averaging and dominated convergence

The dominating function for the rate is integrated against the full
occupation measure. Its restrictions work at all endpoints.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {F A : Point → ℝ} {Fn An : ℕ → Point → ℝ}

def DominatedLimit (ν : Measure Ω) (fn : ℕ → Ω → ℝ) (f : Ω → ℝ) : Prop :=
  ∃ g : Ω → ℝ, Integrable g ν ∧ ∀ᵐ z ∂ν,
    (∀ n, ‖fn n z‖ ≤ g z) ∧ Tendsto (fun n => fn n z) atTop (𝓝 (f z))

namespace DominatedLimit
variable {fn : ℕ → Ω → ℝ} {f : Ω → ℝ}

theorem restrict (h : DominatedLimit ν fn f) (s : Set Ω) :
    DominatedLimit (ν.restrict s) fn f := by
  obtain ⟨g,hi,hh⟩ := h
  exact ⟨g,hi.restrict,ae_restrict_of_ae hh⟩

theorem integral (h : DominatedLimit ν fn f) (hi : ∀ n, Integrable (fn n) ν) :
    Integrable f ν ∧ Tendsto (fun n => ∫ z, fn n z ∂ν) atTop (𝓝 (∫ z, f z ∂ν)) := by
  obtain ⟨g,hg,hh⟩ := h
  have hm := fun n => (hi n).aestronglyMeasurable
  have hl := hh.mono fun _ hz => hz.2
  refine ⟨hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_,
    tendsto_integral_of_dominated_convergence g hm hg (fun n => hh.mono fun _ hz => hz.1 n) hl⟩
  exact hh.mono fun _ hz => le_of_tendsto hz.2.norm (Eventually.of_forall hz.1)

theorem bounded [IsFiniteMeasure ν] {K : ℝ} (hb : ∀ᵐ z ∂ν, ∀ n, ‖fn n z‖ ≤ K)
    (hl : ∀ᵐ z ∂ν, Tendsto (fun n => fn n z) atTop (𝓝 (f z))) : DominatedLimit ν fn f :=
  ⟨_,integrable_const K,hb.and hl⟩

end DominatedLimit

theorem Balance.limit (h : ∀ n, Balance d μ C m (Fn n) (An n))
    (h₀ : DominatedLimit (μ : Measure (ℝ × ℝ)) (fun n z => Fn n (0,z)) (fun z => F (0,z)))
    (ht : ∀ t ∈ Icc 0 d.T,
      DominatedLimit (C t : Measure (ℝ × ℝ)) (fun n z => Fn n (t,z)) (fun z => F (t,z)))
    (ha : DominatedLimit m An A) : Balance d μ C m F A := by
  obtain ⟨hi,hl⟩ := h₀.integral (fun n => (h n).start)
  have he := fun t h' => (ht t h').integral (fun n => (h n).endpoint t h')
  refine ⟨hi,fun t h' => (he t h').1,(ha.integral fun n => (h n).rate).1,fun t h' => ?_⟩
  have hh := ((ha.restrict (Model.past t)).integral fun n => (h n).rate.restrict).2
  exact tendsto_nhds_unique (((he t h').2.sub hl).congr'
    (Eventually.of_forall fun n => (h n).identity t h')) hh

theorem Balance.average [IsFiniteMeasure ν] [IsFiniteMeasure m]
    {f a : Ω → Point → ℝ} (h : ∀ᵐ y ∂ν, Balance d μ C m (f y) (a y))
    (h₀ : Integrable (fun z => f z.1 (0,z.2)) (ν.prod (μ : Measure (ℝ × ℝ))))
    (ht : ∀ t ∈ Icc 0 d.T, Integrable (fun z => f z.1 (t,z.2)) (ν.prod (C t : Measure (ℝ × ℝ))))
    (ha : Integrable (fun z => a z.1 z.2) (ν.prod m)) :
    Balance d μ C m (fun w => ∫ y, f y w ∂ν) (fun w => ∫ y, a y w ∂ν) := by
  refine ⟨h₀.integral_prod_right,fun t h' => (ht t h').integral_prod_right,
    ha.integral_prod_right,fun t h' => ?_⟩
  have hi := ha.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_le_self (s := Model.past t)))
  change (∫ z, (∫ y, f y (t,z) ∂ν) ∂(C t : Measure (ℝ × ℝ))) -
    (∫ z, (∫ y, f y (0,z) ∂ν) ∂(μ : Measure (ℝ × ℝ))) =
    ∫ w in Model.past t, (∫ y, a y w ∂ν) ∂m
  rw [← integral_prod_symm _ (ht t h'),← integral_prod_symm _ h₀,← integral_prod_symm _ hi,
    integral_prod _ (ht t h'),integral_prod _ h₀,integral_prod _ hi,
    ← integral_sub (ht t h').integral_prod_left h₀.integral_prod_left]
  exact integral_congr_ae (h.mono fun _ hy => hy.identity t h')

end
end LSV.Interval
