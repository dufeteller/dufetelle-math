/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.FiniteMomentsAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integrable random coefficients multiplying directional bounds. -/

open Filter MeasureTheory
open scoped ENNReal BigOperators

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- A random field is bounded by an envelope times a random coefficient
with all finite moments. The field and the envelope can be dependent. -/
def FiniteMomentEnvelope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d f : Ω → ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧
    ∃ c : Ω → ℝ, HasAllFiniteMoments μ c ∧ ∀ᵐ z ∂μ, |f z| ≤ |c z| * |d z|

namespace FiniteMomentEnvelope

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d e f g : Ω → ℝ}

private theorem moment_abs (h : HasAllFiniteMoments μ f) :
    HasAllFiniteMoments μ (fun z => |f z|) := fun p hp => MemLp.abs (h p hp)

/-- Addition preserves the common directional envelope. -/
theorem add (hf : FiniteMomentEnvelope μ d f) (hg : FiniteMomentEnvelope μ d g) :
    FiniteMomentEnvelope μ d (f+g) := by
  obtain ⟨hf₀,a,ha,hfa⟩ := hf
  obtain ⟨hg₀,b,hb,hgb⟩ := hg
  refine ⟨hf₀.add hg₀,fun z => |a z|+|b z|,(moment_abs ha).add (moment_abs hb),?_⟩
  filter_upwards [hfa,hgb] with z h₁ h₂
  change |f z+g z| ≤ abs (|a z|+|b z|) * |d z|
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (a z)) (abs_nonneg (b z))),add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- Subtraction preserves the common directional envelope. -/
theorem sub (hf : FiniteMomentEnvelope μ d f) (hg : FiniteMomentEnvelope μ d g) :
    FiniteMomentEnvelope μ d (f-g) := by
  obtain ⟨hf₀,a,ha,hfa⟩ := hf
  obtain ⟨hg₀,b,hb,hgb⟩ := hg
  refine ⟨hf₀.sub hg₀,fun z => |a z|+|b z|,(moment_abs ha).add (moment_abs hb),?_⟩
  filter_upwards [hfa,hgb] with z h₁ h₂
  change |f z-g z| ≤ abs (|a z|+|b z|) * |d z|
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (a z)) (abs_nonneg (b z))),add_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

/-- Multiplication multiplies the two directional envelopes. -/
theorem mul (hf : FiniteMomentEnvelope μ d f) (hg : FiniteMomentEnvelope μ e g) :
    FiniteMomentEnvelope μ (d*e) (f*g) := by
  obtain ⟨hf₀,a,ha,hfa⟩ := hf
  obtain ⟨hg₀,b,hb,hgb⟩ := hg
  refine ⟨hf₀.mul hg₀,a*b,ha.mul hb,?_⟩
  filter_upwards [hfa,hgb] with z h₁ h₂
  change |f z*g z| ≤ |a z*b z| * |d z*e z|
  simp only [abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

/-- A coefficient with finite moments does not change the directional
envelope. -/
theorem of_moments (hf : HasAllFiniteMoments μ f) : FiniteMomentEnvelope μ 1 f :=
  ⟨(hf 2 (by norm_num)).aestronglyMeasurable,f,hf,ae_of_all _ (fun z => by simp)⟩

theorem mul_left (hf : HasAllFiniteMoments μ f) (hg : FiniteMomentEnvelope μ d g) :
    FiniteMomentEnvelope μ d (f*g) := by
  simpa only [one_mul] using (of_moments hf).mul hg

theorem mul_right (hf : FiniteMomentEnvelope μ d f) (hg : HasAllFiniteMoments μ g) :
    FiniteMomentEnvelope μ d (f*g) := by
  simpa only [mul_one] using hf.mul (of_moments hg)

/-- A square-integrable envelope yields an L¹ estimate with a constant
depending only on the L² norm of the coefficient. -/
theorem integral_abs_le (hf : FiniteMomentEnvelope μ d f) (hd : MemLp d 2 μ) :
    ∃ c : Ω → ℝ, HasAllFiniteMoments μ c ∧ Integrable f μ ∧
      (∫ z,|f z| ∂μ) ≤ Real.sqrt (∫ z,(c z)^2 ∂μ)*Real.sqrt (∫ z,(d z)^2 ∂μ) := by
  obtain ⟨hf₀,c,hc,hfc⟩ := hf
  have hc₂ := hc 2 (by norm_num)
  have hi : Integrable (fun z => |c z| * |d z|) μ := hc₂.abs.integrable_mul hd.abs
  have hfI := hi.mono' hf₀ (by simpa only [Real.norm_eq_abs] using hfc)
  refine ⟨c,hc,hfI,(integral_mono_ae hfI.abs hi hfc).trans ?_⟩
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all μ fun z => abs_nonneg (c z)) (ae_of_all μ fun z => abs_nonneg (d z))
    (by rw [ENNReal.ofReal_ofNat]; exact hc₂.abs) (by rw [ENNReal.ofReal_ofNat]; exact hd.abs)
  simpa only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using hCS

/-- A finite sum preserves the common directional envelope. -/
theorem finset_sum {ι : Type*} (s : Finset ι) (d : Ω → ℝ) (f : ι → Ω → ℝ)
    (h : ∀ i ∈ s, FiniteMomentEnvelope μ d (f i)) :
    FiniteMomentEnvelope μ d (∑ i ∈ s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨aestronglyMeasurable_const,0,fun _ _ => by simp,ae_of_all _ (fun _ => by simp)⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end FiniteMomentEnvelope

end DufetelleMath.Probability
