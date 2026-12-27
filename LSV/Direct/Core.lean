/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.JetDensity
import LSV.Direct.Sequence

/-!
# A countable core for the planar equation

We remember the six continuous functions used in the generator and
their six supremum norms. The resulting range is second countable.
Convergence in this range gives pointwise convergence with a common
bound, which suffices for arbitrary integrable currents. No fixed
compact support or global bound on the coefficients is needed.
-/

/-! ## Approximation of jets on the plane -/

open MeasureTheory Set Real Filter TopologicalSpace
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model}
namespace PlaneTest

def component (f : PlaneTest d) : Fin 6 → PlaneTest d :=
  ![f,f.dx,f.dy,f.dx.dx,f.dx.dy,f.dy.dy]

def jet (f : PlaneTest d) (i : Fin 6) : C(ℝ × ℝ,ℝ) × ℝ :=
  (⟨(f.component i).φ,(f.component i).φ.property.1.continuous⟩, ‖(f.component i).bounded‖)

def value (f : PlaneTest d) (ν : ProbabilityMeasure (ℝ × ℝ)) :=
  ∫ z, f.φ z ∂(ν : Measure (ℝ × ℝ))

theorem continuous_value (f : PlaneTest d) : Continuous f.value :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction f.bounded

def Core (φ : ℕ → PlaneTest d) : Prop :=
  ∀ f : PlaneTest d, ∃ r : ℕ → ℕ,
    Tendsto (fun n => (φ (r n)).jet) atTop (𝓝 f.jet)

theorem exists_core (d : Model) : ∃ φ : ℕ → PlaneTest d, Core φ := by
  let f₀ : PlaneTest d := ⟨0⟩
  let J := range (jet (d := d))
  have : Nonempty J := ⟨⟨f₀.jet, f₀,rfl⟩⟩
  obtain ⟨v,hv⟩ := exists_dense_seq J
  choose φ hφ using fun n => (v n).property
  refine ⟨φ, fun f => ?_⟩
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (hv ⟨f.jet,f,rfl⟩)
  choose r hr using hu
  refine ⟨r,(tendsto_subtype_rng.mp hl).congr' (Eventually.of_forall fun n => ?_)⟩
  exact ((hφ (r n)).trans (congrArg Subtype.val (hr n))).symm

variable {f : PlaneTest d} {g : ℕ → PlaneTest d}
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

theorem Core.separates {φ : ℕ → PlaneTest d} (hφ : Core φ) (P : Potential d)
    {μ ν : ProbabilityMeasure (ℝ × ℝ)} (hμ : d.Lives μ) (hν : d.Lives ν)
    (he : ∀ k, (φ k).value μ = (φ k).value ν) : μ = ν := by
  apply P.laws_eq hμ hν
  intro f
  obtain ⟨r,hr⟩ := hφ f.ambient
  exact tendsto_nhds_unique ((value_tends hr μ).congr'
    (Eventually.of_forall fun n => he (r n))) (value_tends hr ν)

/-- Interior coordinates suffice for extraction of laws. The full core is
used for identification of the limiting equation on the entire plane. -/
structure Complete (φ : ℕ → PlaneTest d) where
  core : Core φ
  ψ : ℕ → InteriorTest d
  dense : InteriorTest.Core ψ
  idx : ℕ → ℕ
  sub : ∀ i, φ (idx i) = (ψ i).ambient

theorem complete_family (d : Model) : ∃ φ : ℕ → PlaneTest d, Nonempty (Complete φ) := by
  obtain ⟨f,hf⟩ := exists_core d
  obtain ⟨g,hg⟩ := InteriorTest.exists_core d
  let φ (k : ℕ) := if k%2 = 0 then f (k/2) else (g (k/2)).ambient
  have he (n : ℕ) : φ (2*n) = f n := by simp [φ]
  refine ⟨φ,⟨⟨?_,g,hg,fun i => 2*i+1,?_⟩⟩⟩
  · intro u
    obtain ⟨r,hr⟩ := hf u
    exact ⟨fun n => 2*r n,by simp_rw [he]; exact hr⟩
  · intro i
    unfold φ
    rw [ite_eq_right (by omega),show (2*i+1)/2 = i by omega]

def slice (f : PlaneTest d) (p : Cylinder → ℝ) (t : ℝ) :=
  ∫ z, Model.slice p t z * f.φ z ∂d.plane

end PlaneTest
end
end LSV.Interval

/-! ## Tightness of the joint laws -/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {Q : ℝ → ProbabilityMeasure ℝ}
  {φ : ℕ → PlaneTest d} {L : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)}

namespace PlaneSequence
variable (S : PlaneSequence P μ Q φ L) (q : PriceDensity d.T Q)

theorem slice_probability (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) :
    IsProbabilityMeasure (d.sliceLaw (S.density q n) t) := by
  obtain ⟨hi,hm,_⟩ := (S.W n).joint_slice q (S.θ n) (S.continuous n) ht
  exact withDensity_probability d.plane _ hi (ae_of_all _ fun _ => S.nonnegative q _ _) hm

open scoped Classical in
def law (n : ℕ) (t : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  if ht : t ∈ Icc (S.W n).τ d.T then
    ⟨d.sliceLaw (S.density q n) t, S.slice_probability q n ht⟩ else μ

theorem law_eq (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) :
    (S.law q n t : Measure (ℝ × ℝ)) = d.sliceLaw (S.density q n) t := by
  unfold law
  erw [dite_eq_left ht]
  rfl

theorem law_moment (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) (f : PlaneTest d) :
    (∫ z, f.φ z ∂(S.law q n t : Measure (ℝ × ℝ))) = f.slice (S.density q n) t := by
  rw [S.law_eq q n ht,Model.sliceLaw,integral_withDensity_ofReal _ _
    (Model.slice_measurable (S.measurable q n) t).aemeasurable
    (ae_of_all _ fun _ => S.nonnegative q _ _)]
  rfl

theorem law_controlled {M : ℝ} (hM : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) :
    S.law q n t ∈ P.controlled Q ((M + offset P L) / (L / 2)) := by
  have he := S.law_eq q n ht
  refine ⟨?_,t,⟨(S.W n).hτ.1.le.trans ht.1,ht.2⟩,?_,?_⟩
  · rw [Model.Lives,he]
    exact d.slice_lives _ _
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,he]
    exact ((S.W n).joint_slice q (S.θ n) (S.continuous n) ht).2.2
  obtain ⟨hi,h⟩ := (S.W n).joint_lower (S.θ n) q (S.continuous n) ht (penalty n)
  have hm := (Model.slice_measurable (S.measurable q n) t).aemeasurable (μ := d.plane)
  have h₀ (z : ℝ × ℝ) : 0 ≤ Model.slice (S.density q n) t z := S.nonnegative q _ _
  rw [he,Model.sliceLaw]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (h₀ _),smul_eq_mul]
    exact hi
  rw [integral_withDensity_ofReal _ _ hm (ae_of_all _ h₀)]
  have hl := (S.W n).hL
  rw [S.weight n] at h hl
  have hp := penalty_pos n
  exact (le_div_iff₀' (half_pos hl)).mpr
    ((le_add_of_nonneg_right (by positivity)).trans (h.trans (add_le_add_left (hM n t ht) _)))

theorem compact_laws (hQ : ContinuousOn Q (Icc 0 d.T)) (hμ : d.Lives μ)
    {M : ℝ} (hM : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M) :
    ∃ K : Set (ProbabilityMeasure (ℝ × ℝ)), IsCompact K ∧ μ ∈ K ∧
      (∀ ν ∈ K, d.Lives ν) ∧ ∀ n t, S.law q n t ∈ K := by
  obtain ⟨K,hK,hs,hh⟩ := P.compact_laws hQ ((M + offset P L) / (L / 2))
  refine ⟨insert μ K,hK.insert _,mem_insert _ _,?_,?_⟩
  · rintro ν (rfl | h)
    · exact hμ
    exact hh ν h
  · intro n t
    by_cases ht : t ∈ Icc (S.W n).τ d.T
    · exact mem_insert_of_mem _ (hs (S.law_controlled q hM n ht))
    unfold law
    erw [dite_eq_right ht]
    exact mem_insert _ _

end PlaneSequence
end
end LSV.Interval
