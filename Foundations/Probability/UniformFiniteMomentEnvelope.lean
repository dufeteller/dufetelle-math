/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.FiniteMomentEnvelope
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Common finite-moment coefficients for families of directional envelopes. -/

open Filter MeasureTheory
open scoped ENNReal BigOperators

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- Every member of a family has the indicated directional envelope
with a common random coefficient of all finite moments. -/
def UniformFiniteMomentEnvelope {Ω E : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (d f : E → Ω → ℝ) : Prop :=
  ∃ c : Ω → ℝ, HasAllFiniteMoments μ c ∧
    ∀ k, AEStronglyMeasurable (f k) μ ∧ ∀ᵐ ω ∂μ, |f k ω| ≤ |c ω| * |d k ω|

namespace UniformFiniteMomentEnvelope

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d e f g : E → Ω → ℝ}

private theorem abs_moments {c : Ω → ℝ} (h : HasAllFiniteMoments μ c) :
    HasAllFiniteMoments μ (fun ω => |c ω|) := fun p hp => (h p hp).abs

/-- Adding members with the same direction uses the sum of their common coefficients. -/
theorem add (hf : UniformFiniteMomentEnvelope μ d f) (hg : UniformFiniteMomentEnvelope μ d g) :
    UniformFiniteMomentEnvelope μ d (f+g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨fun ω => |a ω|+|b ω|,(abs_moments ha).add (abs_moments hb),fun k =>
    ⟨(hf k).1.add (hg k).1,?_⟩⟩
  filter_upwards [(hf k).2,(hg k).2] with ω h₁ h₂
  change |f k ω+g k ω| ≤ abs (|a ω|+|b ω|) * |d k ω|
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (a ω)) (abs_nonneg (b ω))),add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- Subtracting members with the same direction uses the sum of their common coefficients. -/
theorem sub (hf : UniformFiniteMomentEnvelope μ d f) (hg : UniformFiniteMomentEnvelope μ d g) :
    UniformFiniteMomentEnvelope μ d (f-g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨fun ω => |a ω|+|b ω|,(abs_moments ha).add (abs_moments hb),fun k =>
    ⟨(hf k).1.sub (hg k).1,?_⟩⟩
  filter_upwards [(hf k).2,(hg k).2] with ω h₁ h₂
  change |f k ω-g k ω| ≤ abs (|a ω|+|b ω|) * |d k ω|
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (a ω)) (abs_nonneg (b ω))),add_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

/-- Multiplication multiplies both common coefficients and both direction envelopes. -/
theorem mul (hf : UniformFiniteMomentEnvelope μ d f) (hg : UniformFiniteMomentEnvelope μ e g) :
    UniformFiniteMomentEnvelope μ (d*e) (f*g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a*b,ha.mul hb,fun k => ⟨(hf k).1.mul (hg k).1,?_⟩⟩
  filter_upwards [(hf k).2,(hg k).2] with ω h₁ h₂
  change |f k ω*g k ω| ≤ |a ω*b ω| * |d k ω*e k ω|
  simp only [abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

/-- A coefficient envelope with unit direction preserves the given direction. -/
theorem mul_left (hf : UniformFiniteMomentEnvelope μ 1 f) (hg : UniformFiniteMomentEnvelope μ d g) :
    UniformFiniteMomentEnvelope μ d (f*g) := by
  simpa only [one_mul] using hf.mul hg

theorem mul_right (hf : UniformFiniteMomentEnvelope μ d f) (hg : UniformFiniteMomentEnvelope μ 1 g) :
    UniformFiniteMomentEnvelope μ d (f*g) := by
  simpa only [mul_one] using hf.mul hg

/-- A coefficient raised to a finite power still has a unit envelope. -/
theorem pow_coeff (hf : UniformFiniteMomentEnvelope μ 1 f) [IsFiniteMeasure μ] (n : ℕ) :
    UniformFiniteMomentEnvelope μ 1 (f^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨1,HasAllFiniteMoments.const 1,fun _ => ⟨aestronglyMeasurable_const,ae_of_all _ (fun _ => by simp)⟩⟩
  | succ n ih => rw [pow_succ]; exact ih.mul_right hf

theorem mul_common_left {a : Ω → ℝ} (ha : HasAllFiniteMoments μ a)
    (hf : UniformFiniteMomentEnvelope μ d f) :
    UniformFiniteMomentEnvelope μ d (fun k => a*f k) := by
  have h : UniformFiniteMomentEnvelope μ (1 : E → Ω → ℝ) (fun _ => a) :=
    ⟨a,ha,fun _ => ⟨(ha 2 (by norm_num)).aestronglyMeasurable,ae_of_all _ (fun _ => by simp)⟩⟩
  change UniformFiniteMomentEnvelope μ d ((fun _ : E => a)*f)
  simpa only [one_mul] using h.mul hf

theorem mul_common_right {a : Ω → ℝ} (hf : UniformFiniteMomentEnvelope μ d f)
    (ha : HasAllFiniteMoments μ a) : UniformFiniteMomentEnvelope μ d (fun k => f k*a) := by
  simpa only [mul_comm] using mul_common_left ha hf

/-- A finite fixing grid preserves the common directional envelope of a sum. -/
theorem finset_sum {ι : Type*} (s : Finset ι) (d : E → Ω → ℝ) (f : ι → E → Ω → ℝ)
    (h : ∀ i ∈ s, UniformFiniteMomentEnvelope μ d (f i)) :
    UniformFiniteMomentEnvelope μ d (∑ i ∈ s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0,fun _ _ => by simp,fun _ => ⟨aestronglyMeasurable_const,ae_of_all _ (fun _ => by simp)⟩⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- An L² directional bound gives a common linear envelope for the
integrated absolute values of the family. -/
theorem integral_abs_le (hf : UniformFiniteMomentEnvelope μ d f) (hd : ∀ k, MemLp (d k) 2 μ) :
    ∃ c : Ω → ℝ, HasAllFiniteMoments μ c ∧ ∀ k,
      Integrable (f k) μ ∧ (∫ z,|f k z| ∂μ) ≤ lpNorm c 2 μ*lpNorm (d k) 2 μ := by
  obtain ⟨c,hc,hf⟩ := hf
  refine ⟨c,hc,fun k => ?_⟩
  obtain ⟨hm,h⟩ := hf k
  have hc₂ := hc 2 (by norm_num)
  have hi : Integrable (fun z => |c z| * |d k z|) μ := hc₂.abs.integrable_mul (hd k).abs
  have hfI := hi.mono' hm (by simpa only [Real.norm_eq_abs] using h)
  refine ⟨hfI,(integral_mono_ae hfI.abs hi h).trans ?_⟩
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all μ fun z => abs_nonneg (c z)) (ae_of_all μ fun z => abs_nonneg (d k z))
    (by rw [ENNReal.ofReal_ofNat]; exact hc₂.abs) (by rw [ENNReal.ofReal_ofNat]; exact (hd k).abs)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hc₂.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (hd k).aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,one_div] using hCS

/-- Products of L⁴ directional sizes give a uniform integrated quadratic bound. -/
theorem integral_abs_le_mul_fourth (hf : UniformFiniteMomentEnvelope μ (d*e) f)
    (hd : ∀ k, MemLp (d k) 4 μ) (he : ∀ k, MemLp (e k) 4 μ) :
    ∃ c : Ω → ℝ, HasAllFiniteMoments μ c ∧ ∀ k,
      Integrable (f k) μ ∧ (∫ z,|f k z| ∂μ) ≤ lpNorm c 2 μ*(lpNorm (d k) 4 μ*lpNorm (e k) 4 μ) := by
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  obtain ⟨c,hc,hE⟩ := hf.integral_abs_le (fun k => (hd k).mul (he k))
  refine ⟨c,hc,fun k => ⟨(hE k).1,(hE k).2.trans ?_⟩⟩
  refine mul_le_mul_of_nonneg_left ?_ lpNorm_nonneg
  rw [← toReal_eLpNorm,← toReal_eLpNorm,← toReal_eLpNorm,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (hd k).eLpNorm_ne_top (he k).eLpNorm_ne_top) ?_
  simpa only [smul_eq_mul,Pi.mul_apply] using
    (eLpNorm_smul_le_mul_eLpNorm (r := 2) (hd k).aestronglyMeasurable (he k).aestronglyMeasurable)

/-- Restricting or reindexing the deterministic parameter family
preserves the same common coefficient. -/
theorem comp_index {Ω A B : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {d f : A → Ω → ℝ} (h : UniformFiniteMomentEnvelope μ d f) (e : B → A) :
    UniformFiniteMomentEnvelope μ (d ∘ e) (f ∘ e) := by
  obtain ⟨c,hc,hf⟩ := h
  exact ⟨c,hc,fun k => hf (e k)⟩

end UniformFiniteMomentEnvelope

namespace UniformFiniteMomentEnvelope

/-- Increasing the absolute directional envelope leaves its common
random coefficient unchanged. -/
theorem mono_size {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d e f : E → Ω → ℝ} (h : UniformFiniteMomentEnvelope μ d f)
    (hSize : ∀ k, ∀ᵐ w ∂μ, |d k w| ≤ |e k w|) : UniformFiniteMomentEnvelope μ e f := by
  obtain ⟨c,hc,hf⟩ := h
  refine ⟨c,hc,fun k => ⟨(hf k).1,?_⟩⟩
  filter_upwards [(hf k).2,hSize k] with w h₁ h₂
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))

end UniformFiniteMomentEnvelope

/-- A finite sum of nonnegative cell sizes dominates each cell size,
while its L⁴ norm is bounded by the sum of the cell budgets. -/
theorem finite_cell_envelope_sum
    {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    (d : ι → E → Ω → ℝ) (h₀ : ∀ i k, ∀ᵐ w ∂μ, 0 ≤ d i k w)
    (hd : ∀ i k, MemLp (d i k) 4 μ)
    (C : ι → ℝ) (κ : E → ℝ) (hSize : ∀ i k, lpNorm (d i k) 4 μ ≤ C i*κ k) :
    let total := ∑ i,d i
    (∀ i k, ∀ᵐ w ∂μ, |d i k w| ≤ |total k w|) ∧
    (∀ k, MemLp (total k) 4 μ ∧ lpNorm (total k) 4 μ ≤ (∑ i,C i)*κ k) := by
  intro total
  classical
  refine ⟨fun i k => ?_,fun k => ?_⟩
  · have h := ae_all_iff.mpr (fun j : ι => h₀ j k)
    filter_upwards [h] with w hw
    change |d i k w| ≤ |(∑ j,d j) k w|
    simp only [Finset.sum_apply,abs_of_nonneg (hw i)]
    exact (Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)).trans (le_abs_self _)
  · let f := fun i => d i k
    have he : total k = ∑ i,f i := by funext w; simp only [total,f,Finset.sum_apply]
    rw [he]
    have hI : MemLp (∑ i,f i) 4 μ := by
      have hs (s : Finset ι) : MemLp (∑ i∈s,f i) 4 μ := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih => rw [Finset.sum_insert hj]; exact (hd j k).add ih
      exact hs Finset.univ
    refine ⟨hI,?_⟩
    calc
      _ ≤ ∑ i,lpNorm (f i) 4 μ := lpNorm_sum_le (fun i _ => hd i k) (by norm_num)
      _ ≤ ∑ i,C i*κ k := Finset.sum_le_sum (fun i _ => hSize i k)
      _ = _ := by rw [← Finset.sum_mul]

end DufetelleMath.Probability
