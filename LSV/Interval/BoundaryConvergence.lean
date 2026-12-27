/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.BoundaryProduct

/-!
# Dominated convergence for the actual boundary cutoffs

Only logarithmic energy and the integrated factor and mixed flux
bounds are used. The first derivative terms need not be integrable
separately before testing with the primitive.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {Q : ℝ → ProbabilityMeasure ℝ} {C : ℝ → ProbabilityMeasure (ℝ × ℝ)}
  {p : Cylinder → ℝ} {m : Measure Point}

variable {D : Directions d} {pn : ℕ → Cylinder → ℝ}

theorem DominatedLimit.replace {fn gn : ℕ → Point → ℝ} {a : Point → ℝ}
    (h : DominatedLimit m fn a) (he : ∀ᵐ w ∂m, ∀ n, gn n w = fn n w) :
    DominatedLimit m gn a := by
  obtain ⟨g,hi,hh⟩ := h
  refine ⟨g,hi,?_⟩
  filter_upwards [hh,he] with z hz h'
  simp only [h']
  exact hz

theorem cutoff_endpoint (P : Potential d) {ν : ProbabilityMeasure (ℝ × ℝ)} (hν : d.Lives ν)
    {t : ℝ} (ht : t ∈ Icc 0 d.T) {J : ℕ → FactorTest d}
    (he : ∀ n, ∀ w ∈ d.domain, (J n).u (Potential.ty w) = cutoff n (P.phi (Potential.ty w)))
    (f : smoothCompactTests) :
    DominatedLimit (ν : Measure (ℝ × ℝ)) (fun n z => (J n).u (Potential.ty (t,z)) * f z)
      (fun z => f z) := by
  have hi : Integrable (fun z => f z) (ν : Measure (ℝ × ℝ)) := compact_lift f measurable_id
  refine ⟨_,hi.norm,?_⟩
  filter_upwards [hν] with z hz
  have hd : (t,z) ∈ d.domain := ⟨ht,hz⟩
  simp only [he _ _ hd]
  refine ⟨fun n => ?_,tendsto_const_nhds.congr' ?_⟩
  · rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ cutoff n _ from Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  filter_upwards [cutoff_eventually (P.phi (Potential.ty (t,z)))] with n hn
  rw [hn.1,one_mul]

theorem InteriorEquation.edge_limit (h : InteriorEquation P μ Q p C)
    (hl : DensityLimit P pn p) (A : Target d) (B : Bounds P D) (hμ : P.Initial μ)
    (f : smoothCompactTests) :
    DominatedLimit (d.occupation p) (P.edgeRate p f) (d.planar p f) := by
  have := hl.finite_occupation
  obtain ⟨ha,he,hm,_⟩ := hl.boundary_control B A h.measurable h.nonnegative hμ
    (h.lives d.T ⟨d.T_pos.le,le_rfl⟩) h.truncated
  have aux {a : Point → ℝ} (hi : Integrable a (d.occupation p)) :
      Integrable (fun w => a w * f w.2) (d.occupation p) := by
    obtain ⟨M,hM⟩ := f.property.2.exists_bound_of_continuous f.property.1.continuous
    exact hi.mul_bdd (f.property.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun _ => hM _)
  have hi := (aux ha).fun_add (P.logFlux_integrable p f hm h.measurable)
  have hj := aux (he.div_const 2)
  obtain ⟨K,_,hk⟩ := cutoff_uniform
  let g := fun w => P.phi (Potential.ty w)
  have h₀ (s : ℝ) : ∀ n, ‖cutoff n s‖ ≤ 1 := by
    intro n
    rw [Real.norm_of_nonneg (show 0 ≤ cutoff n s from Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have h₁ := DominatedLimit.multiply (fn := fun n w => cutoff n (g w)) (f := fun _ => 1)
    (h.products f).1 (ae_of_all _ fun w => ⟨h₀ _,tendsto_const_nhds.congr'
      ((boundary_eventual (g w)).mono fun _ hz => hz.1.symm)⟩)
  have h₂ := DominatedLimit.multiply (fn := fun n w => deriv (cutoff n) (g w)) (f := fun _ => 0)
    hi (ae_of_all _ fun w => ⟨fun n => (hk n _).1,tendsto_const_nhds.congr'
      ((boundary_eventual (g w)).mono fun _ hz => hz.2.1.symm)⟩)
  have h₃ := DominatedLimit.multiply (fn := fun n w => deriv (deriv (cutoff n)) (g w))
    (f := fun _ => 0) hj (ae_of_all _ fun w => ⟨fun n => (hk n _).2,tendsto_const_nhds.congr'
      ((boundary_eventual (g w)).mono fun _ hz => hz.2.2.symm)⟩)
  have hh := (h₁.add h₂).add h₃
  simp only [one_mul,zero_mul,add_zero] at hh
  exact hh

end
end LSV.Interval
