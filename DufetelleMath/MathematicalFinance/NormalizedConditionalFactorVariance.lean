/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.RealizedSquaredReturnInequalities
import Mathlib.Probability.Kernel.Condexp

/-! The unbounded-factor variance bound on genuine conditional fibres. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace DufetelleMath.MathematicalFinance

/-- The realized normalized deviation has the same expectation as the
conditional variance divided by the square of the true conditional mean. -/
theorem integral_sq_factorRatio_sub_one_eq_integral_normalized_condVar
    {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (V : Ω → ℝ) (hV : MemLp V 2 μ)
    (hM : ∀ᵐ x ∂μ, 0 < (μ[V | m]) x)
    (hW : MemLp (fun x => V x / (μ[V | m]) x) 2 μ) :
    (∫ x, (V x / (μ[V | m]) x - 1)^2 ∂μ) =
      ∫ x, (Var[V; μ | m]) x / ((μ[V | m]) x)^2 ∂μ := by
  let M := μ[V | m]
  let w := fun x => (V x / M x - 1)^2
  let z := fun x => (V x - M x)^2
  let k := fun x => (M x ^ 2)⁻¹
  have hk : StronglyMeasurable[m] k :=
    ((stronglyMeasurable_condExp (m := m) (f := V) (μ := μ)).measurable.pow_const 2).inv.stronglyMeasurable
  have hz : Integrable z μ := (hV.sub (hV.condExp one_le_two)).integrable_sq
  have hw : Integrable w μ := (hW.sub (memLp_const 1)).integrable_sq
  have he : w =ᵐ[μ] k * z := by
    filter_upwards [hM] with x hx
    have hp : M x ≠ 0 := hx.ne'
    change (V x / M x - 1)^2 = (M x ^ 2)⁻¹ * (V x - M x)^2
    field_simp
  have hh := (condExp_congr_ae (m := m) he).trans
    (condExp_mul_of_stronglyMeasurable_left hk (hw.congr he) hz)
  rw [← integral_condExp (f := w) hm]
  apply integral_congr_ae
  filter_upwards [hh] with x hx
  rw [hx]
  change (M x ^ 2)⁻¹ * (μ[z | m]) x = _
  rw [div_eq_mul_inv, mul_comm]
  rfl

set_option maxHeartbeats 1600000 in
/-- The average conditional relative variance of a positive factor is
controlled by one direct fourth moment and one reciprocal fourth moment. -/
theorem integral_normalized_condVar_le_fourth_moments
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (V : Ω → ℝ) (r : ℝ) (hMeas : @Measurable Ω ℝ m₀ _ V)
    (hp : ∀ᵐ x ∂μ, 0 < V x) (hV : MemLp V 2 μ)
    (hd : MemLp (fun x => (V x - r)^2) 2 μ)
    (hi : MemLp (fun x => ((V x)^2)⁻¹) 2 μ) :
    (∫ x, (Var[V; μ | m]) x / ((μ[V | m]) x)^2 ∂μ) ≤
      Real.sqrt ((∫ x, (V x - r)^4 ∂μ) * (∫ x, ((V x)^4)⁻¹ ∂μ)) := by
  let K : @Kernel Ω Ω m m₀ := condExpKernel (mΩ := m₀) μ m
  let _ : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (condExpKernel (mΩ := m₀) μ m))
  let M := μ[V | m]
  let f := fun x => (V x - r)^2
  let g := fun x => ((V x)^2)⁻¹
  let A := μ[f | m]
  let B := μ[g | m]
  have hv := hV.integrable one_le_two
  have hV₂ := hV.integrable_sq
  have hf := hd.integrable one_le_two
  have hg := hi.integrable one_le_two
  have hpos : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, 0 < V y := by
    apply ae_of_ae_trim (m := m) hm
    apply Measure.ae_ae_of_ae_comp
    dsimp only [K]
    rwa [condExpKernel_comp_trim (mΩ := m₀) (μ := μ) hm]
  have hM := condExp_ae_eq_integral_condExpKernel (mΩ := m₀) (μ := μ) hm hv
  have hS := condExp_ae_eq_integral_condExpKernel (mΩ := m₀) (μ := μ) hm hV₂
  have hA := condExp_ae_eq_integral_condExpKernel (mΩ := m₀) (μ := μ) hm hf
  have hB := condExp_ae_eq_integral_condExpKernel (mΩ := m₀) (μ := μ) hm hg
  have hVar := condVar_ae_eq_condExp_sq_sub_sq_condExp (m₀ := m₀) (μ := μ) hm hV
  have hPoint : ∀ᵐ x ∂μ, (Var[V; μ | m]) x / (M x)^2 ≤ A x * B x := by
    filter_upwards [hpos,hM,hS,hA,hB,hVar,hv.condExpKernel_ae (m := m) (mΩ := m₀),
      hV₂.condExpKernel_ae (m := m) (mΩ := m₀), hg.condExpKernel_ae (m := m) (mΩ := m₀)] with x
        hpx hMx hSx hAx hBx hVarx hvx hVx₂ hgx
    let _ : IsProbabilityMeasure (K x) := inferInstance
    have hVx : MemLp V 2 (K x) :=
      (memLp_two_iff_integrable_sq (μ := K x) (m := m₀) hMeas.aestronglyMeasurable).mpr hVx₂
    have hm' : 0 < ∫ y, V y ∂K x := by
      apply (integral_pos_iff_support_of_nonneg_ae (hpx.mono fun _ h => h.le) hvx).mpr
      have h' : K x (Function.support V) = K x Set.univ := by
        exact measure_congr (hpx.mono fun _ hy => propext ⟨fun _ => trivial,fun _ => hy.ne'⟩)
      rw [h',measure_univ]
      exact zero_lt_one
    have hFibre := integral_sq_normalizedFactor_sub_one_le_of_inverse_moment (m₀ := m₀) (μ := K x) V r hVx hpx hgx hm'
    dsimp only at hFibre
    rw [integral_sq_normalizedFactor_sub_one_eq (m₀ := m₀) (μ := K x) V hVx hm'] at hFibre
    change M x = ∫ y, V y ∂K x at hMx
    change A x = ∫ y, f y ∂K x at hAx
    change B x = ∫ y, g y ∂K x at hBx
    rw [hVarx]
    change ((μ[(fun y => V y^2) | m]) x - (M x)^2) / (M x)^2 ≤ A x * B x
    rw [hSx,hMx,hAx,hBx]
    have hme : (∫ y, V y ∂K x)^2 ≠ 0 := pow_ne_zero _ hm'.ne'
    rw [sub_div,div_self hme]
    exact hFibre
  have hAB : Integrable (fun x => A x * B x) μ :=
    memLp_one_iff_integrable.mp ((hd.condExp one_le_two).mul (hi.condExp one_le_two))
  have h₀ : ∀ᵐ x ∂μ, 0 ≤ (Var[V; μ | m]) x / (M x)^2 := by
    have hcv : 0 ≤ᵐ[μ] Var[V; μ | m] :=
      condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    exact hcv.mono (fun x hx => div_nonneg hx (sq_nonneg _))
  have ho := integral_nonnegative_conditionalMomentProduct_le (m₀ := m₀) (μ := μ) m f g
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => inv_nonneg.mpr (sq_nonneg _)) hd hi
  refine (integral_mono_of_nonneg h₀ hAB hPoint).trans ?_
  simpa only [f,g,← pow_mul,inv_pow] using ho

/-- The average normalized conditional variance has a uniform bound when
all factor values lie in the same positive interval. -/
theorem integral_normalized_condVar_le_of_bounds
    {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (V : Ω → ℝ) (hV : AEMeasurable V μ)
    {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) (hb : ∀ᵐ x ∂μ, l ≤ V x ∧ V x ≤ L) :
    (∫ x, (Var[V; μ | m]) x / ((μ[V | m]) x)^2 ∂μ) ≤ (L-l)^2 / (4*L*l) := by
  let M := μ[V | m]
  let S := μ[(fun x => V x ^ 2) | m]
  have hV₂ : MemLp V 2 μ := memLp_of_bounded hb hV.aestronglyMeasurable 2
  have hv := hV₂.integrable one_le_two
  have hv₂ := hV₂.integrable_sq
  have hM : ∀ᵐ x ∂μ, l ≤ M x := by
    have hh := condExp_mono (m := m) (integrable_const l) hv (hb.mono fun _ hx => hx.1)
    rw [condExp_const hm] at hh
    exact hh
  have hlin := (hv.const_mul (L+l)).sub (integrable_const (L*l))
  have hS : ∀ᵐ x ∂μ, S x ≤ (L+l) * M x - L*l := by
    have hpt : ∀ᵐ x ∂μ, V x ^ 2 ≤ (L+l) * V x - L*l := by
      filter_upwards [hb] with x hx
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
    have he := condExp_sub (m := m) (hv.const_mul (L+l)) (integrable_const (L*l))
    have hh := condExp_mono (m := m) hv₂ hlin hpt
    filter_upwards [hh, he, condExp_smul (m := m) (L+l) V] with x hx hy hz
    change S x ≤ (μ[(fun x => (L+l) * V x) - (fun _ => L*l) | m]) x at hx
    rw [hy, Pi.sub_apply, condExp_const hm] at hx
    rw [show (fun x => (L+l) * V x) = (L+l) • V from rfl, hz] at hx
    exact hx
  have hVar := condVar_ae_eq_condExp_sq_sub_sq_condExp (m₀ := m₀) (μ := μ) hm hV₂
  have hpt : ∀ᵐ x ∂μ, (Var[V; μ | m]) x / (M x)^2 ≤ (L-l)^2 / (4*L*l) := by
    filter_upwards [hM,hS,hVar] with x hmx hsx hvx
    have hm₀ := hl.trans_le hmx
    rw [hvx]
    change (S x - (M x)^2) / (M x)^2 ≤ (L-l)^2 / (4*L*l)
    rw [sub_div,div_self (pow_ne_zero _ hm₀.ne')]
    exact normalized_conditionalVariance_le_of_interval hl hL hm₀ hsx
  have h₀ : ∀ᵐ x ∂μ, 0 ≤ (Var[V; μ | m]) x / (M x)^2 :=
    (condExp_nonneg (m := m) (ae_of_all _ fun _ => sq_nonneg _)).mono
      (fun _ hx => div_nonneg hx (sq_nonneg _))
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_of_nonneg h₀ (integrable_const _) hpt

/-- A normalized conditional-variance budget bounds the instantaneous
variance of the actual calibrated product. -/
theorem variance_normalizedCalibratedFactor_le
    {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) (a V : Ω → ℝ)
    (ha : StronglyMeasurable[m] a) (hV : MemLp V 2 μ)
    (hM : ∀ᵐ x ∂μ, 0 < (μ[V | m]) x)
    (hW : MemLp (fun x => V x / (μ[V | m]) x) 2 μ)
    (hL2 : MemLp (fun x => a x * (V x / (μ[V | m]) x)) 2 μ) {A d v : ℝ}
    (hBound : ∀ᵐ x ∂μ, 0 ≤ a x ∧ a x ≤ A * (1 + d))
    (haVar : Var[a; μ] ≤ (A*d)^2)
    (hVVar : (∫ x, (Var[V; μ | m]) x / ((μ[V | m]) x)^2 ∂μ) ≤ v) :
    Var[fun x => a x * (V x / (μ[V | m]) x); μ] ≤ A^2 * (d^2 + (1+d)^2*v) := by
  have hWmean := condExp_div_condExp_eq_one_of_positive (m₀ := m₀) (μ := μ) V
    (hV.integrable one_le_two) hM (hW.integrable one_le_two)
  refine variance_calibratedLevel_mul_factorRatio_le (m₀ := m₀) (μ := μ) hm a _ ha hW hWmean hL2 hBound haVar ?_
  rw [integral_sq_factorRatio_sub_one_eq_integral_normalized_condVar (m₀ := m₀) (μ := μ) hm V hV hM hW]
  exact hVVar

end DufetelleMath.MathematicalFinance
