/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.SectionDerivativeBridge
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! a jointly Borel representative of a sectional derivative.
The construction uses only countably many forward difference quotients.
No differentiability in the parameter space is assumed. -/
open MeasureTheory Set Filter
open scoped Topology
open LSV.Heston LSV.HestonPreparation
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section

/-- An explicit countable description of the locus of convergent real sequences. -/
theorem positive_cauchy_locus_measurable {U : Type*} [MeasurableSpace U]
    (Q : ℕ → U → ℝ) (hQ : ∀ n, Measurable (Q n)) :
    MeasurableSet {u | CauchySeq (fun n => Q n u)} := by
  let E (k N i j : ℕ) : Set U := {u | dist (Q (N+i) u) (Q (N+j) u) < epsilon k}
  have hE (k N i j : ℕ) : MeasurableSet (E k N i j) :=
    measurableSet_lt ((hQ _).dist (hQ _)) measurable_const
  have heq : {u | CauchySeq (fun n => Q n u)} = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ i : ℕ, ⋂ j : ℕ, E k N i j := by
    ext u
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion, E]
    constructor
    · intro h k
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h (epsilon k) (epsilon_pos k)
      exact ⟨N,fun i j => hN _ (Nat.le_add_right N i) _ (Nat.le_add_right N j)⟩
    · intro h
      apply Metric.cauchySeq_iff.mpr
      intro r hr
      obtain ⟨k,hk⟩ := eventually_atTop.1 (positive_epsilon_tendsto_zero.eventually (gt_mem_nhds hr))
      obtain ⟨N,hN⟩ := h k
      refine ⟨N,fun i hi j hj => ?_⟩
      have hh := hN (i-N) (j-N)
      rw [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj] at hh
      exact hh.trans (hk k le_rfl)
  rw [heq]
  exact MeasurableSet.iInter (fun k => MeasurableSet.iUnion (fun N =>
    MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => hE k N i j))))

/-- A Borel extension of the pointwise limit, with value zero on the
non-Cauchy locus. The sequence is first set to zero there. -/
theorem positive_measurable_sequence_limit {U : Type*} [MeasurableSpace U]
    (Q : ℕ → U → ℝ) (hQ : ∀ n, Measurable (Q n)) :
    ∃ D : U → ℝ, Measurable D ∧
      ∀ u l, Tendsto (fun n => Q n u) atTop (𝓝 l) → D u = l := by
  let E : Set U := {u | CauchySeq (fun n => Q n u)}
  have hE : MeasurableSet E := positive_cauchy_locus_measurable Q hQ
  let R (n : ℕ) := E.indicator (Q n)
  have hR (n : ℕ) : Measurable (R n) := (hQ n).indicator hE
  have hlim (u : U) : ∃ l : ℝ, Tendsto (fun n => R n u) atTop (𝓝 l) := by
    by_cases hu : u ∈ E
    · obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hu
      exact ⟨l,by simpa only [R,Set.indicator_of_mem hu] using hl⟩
    · exact ⟨0,by simp only [R,Set.indicator_of_notMem hu]; exact tendsto_const_nhds⟩
  choose D hD using hlim
  refine ⟨D,measurable_of_tendsto_metrizable hR (tendsto_pi_nhds.mpr hD),?_⟩
  intro u l hl
  have hu : u ∈ E := hl.cauchySeq
  exact tendsto_nhds_unique (hD u) (by simpa only [R,Set.indicator_of_mem hu] using hl)

/-- Forward physical differences, jointly measurable even when the
parameter dependence is only Borel. -/
def positiveForwardDifference {U : Type*} (f : U × ℝ → ℝ) (n : ℕ) (u : U × ℝ) : ℝ :=
  (f (u.1,u.2+epsilon n)-f u)/epsilon n

theorem positive_forward_difference_measurable {U : Type*} [MeasurableSpace U]
    (f : U × ℝ → ℝ) (hf : Measurable f) (n : ℕ) :
    Measurable (positiveForwardDifference f n) := by
  exact ((hf.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub hf).div_const _

theorem positive_forward_difference_tendsto {U : Type*} (f : U × ℝ → ℝ)
    (u : U × ℝ) (D : ℝ) (hD : HasDerivAt (fun y => f (u.1,y)) D u.2) :
    Tendsto (fun n => positiveForwardDifference f n u) atTop (𝓝 D) := by
  have hp : Tendsto epsilon atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨positive_epsilon_tendsto_zero,Eventually.of_forall epsilon_pos⟩
  have h := hD.tendsto_slope_zero_right.comp hp
  simpa only [Function.comp_def,positiveForwardDifference,smul_eq_mul,div_eq_mul_inv,mul_comm] using h

/-- The selected derivative is Borel and agrees at *every* point of
sectional differentiability. No measurable choice of exceptional sets. -/
theorem positive_borel_section_derivative {U : Type*} [MeasurableSpace U]
    (f : U × ℝ → ℝ) (hf : Measurable f) :
    ∃ D : U × ℝ → ℝ, Measurable D ∧ ∀ u d,
      HasDerivAt (fun y => f (u.1,y)) d u.2 → D u = d := by
  obtain ⟨D,hDm,hD⟩ := positive_measurable_sequence_limit (positiveForwardDifference f)
    (positive_forward_difference_measurable f hf)
  exact ⟨D,hDm,fun u d hd => hD u d (positive_forward_difference_tendsto f u d hd)⟩

/-- Clip weighted derivatives at the actual book envelope. This makes the
bound everywhere true, without changing any value at an admissible point. -/
def positiveClipDerivative (W d : ℝ) : ℝ := max (-W) (min W d)

theorem positive_clip_derivative_bound (W d : ℝ) (hW : 0 ≤ W) :
    |positiveClipDerivative W d| ≤ W := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem positive_clip_derivative_eq (W d : ℝ) (h : |d| ≤ W) :
    positiveClipDerivative W d = d := by
  unfold positiveClipDerivative
  rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

end
end LSV.PositiveFactor.Scaffold
