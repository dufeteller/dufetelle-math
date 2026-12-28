/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpOperatorFamily
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! Bounded Borel marks and inverse-weighted tests on Bochner traces. -/

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.Analysis

private def scalarBorelOperator (c : ℝ) : ℝ →L[ℝ] ℝ :=
  c • ContinuousLinearMap.id ℝ ℝ

private theorem norm_scalarBorelOperator (c : ℝ) : ‖scalarBorelOperator c‖ = ‖c‖ := by
  simp [scalarBorelOperator, norm_smul]

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- An essentially bounded measurable mark acts on the same trace
space as smooth bounded marks, including indicators of measurable sets. -/
noncomputable def lpMeasurableMark {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : S → ℝ) (hg : AEStronglyMeasurable g μ)
    (B : ℝ≥0) (hB : ∀ᵐ x ∂μ, ‖g x‖ ≤ B) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  lpOperatorFamily (fun x => scalarBorelOperator (g x))
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable hg)
    B (hB.mono fun x hx => (norm_scalarBorelOperator (g x)).trans_le hx)

theorem lpMeasurableMark_coe {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : S → ℝ) (hg : AEStronglyMeasurable g μ)
    (B : ℝ≥0) (hB : ∀ᵐ x ∂μ, ‖g x‖ ≤ B) (u : Lp ℝ p μ) :
    lpMeasurableMark g hg B hB u =ᵐ[μ] fun x => g x * u x :=
  lpOperatorFamily_coe (fun x => scalarBorelOperator (g x))
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable hg)
    B (hB.mono fun x hx => (norm_scalarBorelOperator (g x)).trans_le hx) u

theorem norm_lpMeasurableMark_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : S → ℝ) (hg : AEStronglyMeasurable g μ)
    (B : ℝ≥0) (hB : ∀ᵐ x ∂μ, ‖g x‖ ≤ B) :
    ‖(lpMeasurableMark g hg B hB : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ B.coe_nonneg fun u => ?_
  have hm : ∀ᵐ x ∂μ, ‖lpMeasurableMark g hg B hB u x‖ ≤ (B : ℝ) * ‖u x‖ := by
    filter_upwards [lpMeasurableMark_coe g hg B hB u, hB] with x hx hBx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right hBx (norm_nonneg _)
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (Lp.aestronglyMeasurable (lpMeasurableMark g hg B hB u)) hm p
  have ht : ENNReal.ofReal (B : ℝ) * eLpNorm u p μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)
  have hReal := ENNReal.toReal_mono ht h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal B.coe_nonneg, ← Lp.norm_def, ← Lp.norm_def] at hReal

/-- For a trace in conjugated coordinates, test a physical density by
pairing the trace with the corresponding inverse-weighted test. -/
noncomputable def weightedL2Test (ψ H : S → ℝ) (h : MemLp (fun x => ψ x / H x) 2 μ) :
    Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (h.toLp _)

theorem weightedL2Test_apply (ψ H : S → ℝ) (h : MemLp (fun x => ψ x / H x) 2 μ)
    (u : Lp ℝ 2 μ) :
    weightedL2Test ψ H h u = ∫ x, ψ x * (u x / H x) ∂μ := by
  rw [weightedL2Test, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp h] with x hx
  rw [hx, Real.inner_apply]
  ring

theorem norm_weightedL2Test_le (ψ H : S → ℝ) (h : MemLp (fun x => ψ x / H x) 2 μ) :
    ‖weightedL2Test ψ H h‖ ≤ ‖h.toLp _‖ := by
  rw [weightedL2Test, innerSL_apply_norm]

/-- A measurable mark on the conjugated trace pairs exactly as
multiplication of the physical density by that same mark. -/
theorem weightedL2Test_lpMeasurableMark (ψ H : S → ℝ) (h : MemLp (fun x => ψ x / H x) 2 μ)
    (g : S → ℝ) (hg : AEStronglyMeasurable g μ)
    (B : ℝ≥0) (hB : ∀ᵐ x ∂μ, ‖g x‖ ≤ B) (u : Lp ℝ 2 μ) :
    weightedL2Test ψ H h (lpMeasurableMark g hg B hB u) =
      ∫ x, (g x * ψ x) * (u x / H x) ∂μ := by
  rw [weightedL2Test_apply]
  apply integral_congr_ae
  filter_upwards [lpMeasurableMark_coe g hg B hB u] with x hx
  rw [hx]
  ring

/-- A bounded measurable physical test has an L² representative after
division by the weight, provided the inverse weight is square integrable. -/
theorem memLp_div_weight_of_bounded
    (ψ H : S → ℝ) (hψ : AEStronglyMeasurable ψ μ)
    (hH : MemLp (fun x => (H x)⁻¹) 2 μ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B) :
    MemLp (fun x => ψ x / H x) 2 μ := by
  have hm : AEStronglyMeasurable (fun x => ψ x / H x) μ := by
    simpa only [div_eq_mul_inv, Pi.mul_def] using hψ.mul hH.aestronglyMeasurable
  refine (hH.norm.const_mul B).mono' hm ?_
  filter_upwards [hB] with x hx
  rw [div_eq_mul_inv, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Inverse weight in L² supplies the terminal mass on the weighted
trace, with the norm predicted by Cauchy–Schwarz. -/
noncomputable def weightedL2Mass (H : S → ℝ) (hH : MemLp (fun x => (H x)⁻¹) 2 μ) :
    Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (hH.toLp _)

theorem weightedL2Mass_apply (H : S → ℝ) (hH : MemLp (fun x => (H x)⁻¹) 2 μ)
    (u : Lp ℝ 2 μ) :
    weightedL2Mass H hH u = ∫ x, u x / H x ∂μ := by
  rw [weightedL2Mass, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hH] with x hx
  rw [hx, Real.inner_apply, div_eq_mul_inv, mul_comm]

theorem norm_weightedL2Mass_eq (H : S → ℝ) (hH : MemLp (fun x => (H x)⁻¹) 2 μ) :
    ‖weightedL2Mass H hH‖ = ‖hH.toLp _‖ :=
  innerSL_apply_norm _ _

theorem integrable_weightedL2Density (H : S → ℝ) (hH : MemLp (fun x => (H x)⁻¹) 2 μ)
    (u : Lp ℝ 2 μ) :
    Integrable (fun x => u x / H x) μ := by
  simpa only [div_eq_mul_inv, Pi.mul_def] using (Lp.memLp u).integrable_mul hH

omit [MeasurableSpace S] in
private theorem norm_digital_le (s : Set S) (x : S) :
    ‖s.indicator (1 : S → ℝ) x‖ ≤ (1 : ℝ) := by
  classical
  by_cases hx : x ∈ s <;> simp [indicator_of_mem, indicator_of_notMem, hx]

/-- Digital marking is the trace projection onto the event itself.
The definition preserves any mass carried by the boundary of that event. -/
noncomputable def lpDigitalMark {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Set S) (hs : MeasurableSet s) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  lpMeasurableMark (s.indicator 1) ((measurable_const.indicator hs).aestronglyMeasurable)
    1 (ae_of_all _ (norm_digital_le s))

theorem lpDigitalMark_coe {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Set S) (hs : MeasurableSet s) (u : Lp ℝ p μ) :
    lpDigitalMark s hs u =ᵐ[μ] s.indicator u := by
  unfold lpDigitalMark
  filter_upwards [lpMeasurableMark_coe (s.indicator 1)
    ((measurable_const.indicator hs).aestronglyMeasurable) 1
    (ae_of_all _ (norm_digital_le s)) u] with x hx
  classical
  by_cases hxS : x ∈ s <;> simp [hx, indicator_of_mem, indicator_of_notMem, hxS]

theorem norm_lpDigitalMark_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Set S) (hs : MeasurableSet s) :
    ‖(lpDigitalMark s hs : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)‖ ≤ 1 := by
  unfold lpDigitalMark
  exact norm_lpMeasurableMark_le _ _ _ _

theorem lpDigitalMark_idempotent {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Set S) (hs : MeasurableSet s) (u : Lp ℝ p μ) :
    lpDigitalMark s hs (lpDigitalMark s hs u) = lpDigitalMark s hs u := by
  apply Lp.ext
  filter_upwards [lpDigitalMark_coe s hs (lpDigitalMark s hs u), lpDigitalMark_coe s hs u]
    with x h₁ h₂
  classical
  by_cases hx : x ∈ s <;> simp [h₁, h₂, indicator_of_mem, indicator_of_notMem, hx]

theorem weightedL2Mass_lpDigitalMark
    (H : S → ℝ) (hH : MemLp (fun x => (H x)⁻¹) 2 μ)
    (s : Set S) (hs : MeasurableSet s) (u : Lp ℝ 2 μ) :
    weightedL2Mass H hH (lpDigitalMark s hs u) = ∫ x in s, u x / H x ∂μ := by
  rw [weightedL2Mass_apply, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [lpDigitalMark_coe s hs u] with x hx
  classical
  by_cases hxS : x ∈ s <;> simp [hx, indicator_of_mem, indicator_of_notMem, hxS]

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A finite-memory mark maps the trace in each previous state to
weighted contributions in the possible next states. -/
noncomputable def lpMemoryMark {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : J → I → S → ℝ) (hg : ∀ j i, AEStronglyMeasurable (g j i) μ)
    (B : J → I → ℝ≥0) (hB : ∀ j i, ∀ᵐ x ∂μ, ‖g j i x‖ ≤ B j i) :
    (I → Lp ℝ p μ) →L[ℝ] (J → Lp ℝ p μ) :=
  ContinuousLinearMap.pi fun j =>
    ∑ i, (lpMeasurableMark (g j i) (hg j i) (B j i) (hB j i)).comp (ContinuousLinearMap.proj i)

/-- In the maximum norm on the finite product of trace spaces, the
largest row sum of the bounds controls a memory update. -/
theorem norm_lpMemoryMark_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : J → I → S → ℝ) (hg : ∀ j i, AEStronglyMeasurable (g j i) μ)
    (B : J → I → ℝ≥0) (hB : ∀ j i, ∀ᵐ x ∂μ, ‖g j i x‖ ≤ B j i)
    {C : ℝ} (hC : 0 ≤ C) (hRow : ∀ j, (∑ i, (B j i : ℝ)) ≤ C) :
    ‖(lpMemoryMark g hg B hB : (I → Lp ℝ p μ) →L[ℝ] (J → Lp ℝ p μ))‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg u))).mpr
  intro j
  change ‖(∑ i, (lpMeasurableMark (g j i) (hg j i) (B j i) (hB j i)).comp (ContinuousLinearMap.proj i)) u‖ ≤ _
  rw [sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, (B j i : ℝ) * ‖u‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      let M : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := lpMeasurableMark (g j i) (hg j i) (B j i) (hB j i)
      change ‖M (u i)‖ ≤ (B j i : ℝ) * ‖u‖
      exact (M.le_of_opNorm_le (norm_lpMeasurableMark_le _ _ _ _) _).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (B j i).coe_nonneg)
    _ = (∑ i, (B j i : ℝ)) * ‖u‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hRow j) (norm_nonneg _)

omit [Fintype J] in
theorem lpMemoryMark_coe {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : J → I → S → ℝ) (hg : ∀ j i, AEStronglyMeasurable (g j i) μ)
    (B : J → I → ℝ≥0) (hB : ∀ j i, ∀ᵐ x ∂μ, ‖g j i x‖ ≤ B j i)
    (u : I → Lp ℝ p μ) (j : J) :
    (lpMemoryMark g hg B hB u j : S → ℝ) =ᵐ[μ] fun x => ∑ i, g j i x * u i x := by
  change ((∑ i, (lpMeasurableMark (g j i) (hg j i) (B j i) (hB j i)).comp (ContinuousLinearMap.proj i)) u :
    S → ℝ) =ᵐ[μ] _
  rw [sum_apply]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have ha := ae_all_iff.mpr fun i => lpMeasurableMark_coe (g j i) (hg j i) (B j i) (hB j i) (u i)
  filter_upwards [ha] with x hx
  exact Finset.sum_congr rfl (fun i _ => hx i)

omit [Fintype J] in
theorem weightedL2Test_lpMemoryMark
    (g : J → I → S → ℝ) (hg : ∀ j i, AEStronglyMeasurable (g j i) μ)
    (B : J → I → ℝ≥0) (hB : ∀ j i, ∀ᵐ x ∂μ, ‖g j i x‖ ≤ B j i)
    (ψ H : S → ℝ) (h : MemLp (fun x => ψ x / H x) 2 μ)
    (u : I → Lp ℝ 2 μ) (j : J) :
    weightedL2Test ψ H h (lpMemoryMark g hg B hB u j) =
      ∑ i, ∫ x, (g j i x * ψ x) * (u i x / H x) ∂μ := by
  change weightedL2Test ψ H h
    ((∑ i, (lpMeasurableMark (g j i) (hg j i) (B j i) (hB j i)).comp (ContinuousLinearMap.proj i)) u) = _
  rw [sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => weightedL2Test_lpMeasurableMark ψ H h (g j i) (hg j i) (B j i) (hB j i) (u i)

end DufetelleMath.Analysis
