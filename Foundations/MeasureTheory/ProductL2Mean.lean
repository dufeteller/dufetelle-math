/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.CenteredDensityEnergy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Averaging an `L²` state in a probability factor. -/

open Filter InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) [SFinite μ] (γ : Measure Y) [IsProbabilityMeasure γ]

private theorem memLp_square_fibre_average {f : X × Y → ℝ} (hf : MemLp f 2 (μ.prod γ)) :
    MemLp (fun x => ∫ y, f (x,y) ∂γ) 2 μ ∧
      (∫ x, (∫ y, f (x,y) ∂γ)^2 ∂μ) ≤ ∫ z, (f z)^2 ∂μ.prod γ := by
  let F (x : X) := ∫ y, f (x,y) ∂γ
  let G (x : X) := ∫ y, (f (x,y))^2 ∂γ
  have hF : AEStronglyMeasurable F μ := hf.aestronglyMeasurable.integral_prod_right'
  have hG : Integrable G μ := hf.integrable_sq.integral_prod_left
  have hle : ∀ᵐ x ∂μ, (F x)^2 ≤ G x := by
    filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.integrable_sq.prod_right_ae] with x hx hi
    have h := (integrable_weighted_pairing_and_integral_sq_le γ
      (fun _ => 1) (fun y => f (x,y)) (fun _ => 1) aestronglyMeasurable_const hx
      aestronglyMeasurable_const (ae_of_all _ fun _ => zero_le_one)
      (by simpa only [one_mul] using hi) (by simp)).2
    simpa only [F, G, one_mul, one_pow, mul_one, integral_const, probReal_univ, smul_eq_mul] using h
  have hiF : Integrable (fun x => (F x)^2) μ :=
    hG.mono' (hF.pow 2) (hle.mono fun x hx => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq hF).mpr hiF, ?_⟩
  rw [integral_prod _ hf.integrable_sq]
  exact integral_mono_ae hiF hG hle

private theorem integral_square_eq_norm_sq {Z : Type*} [MeasurableSpace Z]
    {ζ : Measure Z} (f : Lp ℝ 2 ζ) : (∫ x, (f x)^2 ∂ζ) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [pow_two]

private theorem ae_integrable_probability_fibre {f : X × Y → ℝ} (hf : MemLp f 2 (μ.prod γ)) :
    ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) γ := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.integrable_sq.prod_right_ae] with x hx hi
  exact ((memLp_two_iff_integrable_sq hx).mpr hi).integrable (by norm_num)

/-- The mean over the probability factor is a contraction on square-integrable states. -/
noncomputable def productL2Mean : Lp ℝ 2 (μ.prod γ) →L[ℝ] Lp ℝ 2 μ := by
  let F (f : Lp ℝ 2 (μ.prod γ)) (x : X) := ∫ y, f (x,y) ∂γ
  have hF (f : Lp ℝ 2 (μ.prod γ)) : MemLp (F f) 2 μ :=
    (memLp_square_fibre_average μ γ (Lp.memLp f)).1
  let L : Lp ℝ 2 (μ.prod γ) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun f := (hF f).toLp (F f)
      map_add' f g := by
        rw [← MemLp.toLp_add (hF f) (hF g)]
        apply MemLp.toLp_congr
        filter_upwards [Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_add f g),
          ae_integrable_probability_fibre μ γ (Lp.memLp f),
          ae_integrable_probability_fibre μ γ (Lp.memLp g)] with x hx hf hg
        change (∫ y, (f+g) (x,y) ∂γ) = (∫ y, f (x,y) ∂γ) + (∫ y, g (x,y) ∂γ)
        have he : (fun y => (f+g) (x,y)) =ᵐ[γ] fun y => f (x,y)+g (x,y) := hx
        rw [integral_congr_ae he, integral_add hf hg]
      map_smul' c f := by
        change _ = c • _
        rw [← MemLp.toLp_const_smul c (hF f)]
        apply MemLp.toLp_congr
        filter_upwards [Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_smul c f)] with x hx
        change (∫ y, (c • f) (x,y) ∂γ) = c • (∫ y, f (x,y) ∂γ)
        have he : (fun y => (c • f) (x,y)) =ᵐ[γ] fun y => c • f (x,y) := hx
        rw [integral_congr_ae he, integral_smul] }
  refine L.mkContinuous 1 fun f => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← integral_square_eq_norm_sq, ← integral_square_eq_norm_sq]
  have h := (memLp_square_fibre_average μ γ (Lp.memLp f)).2
  refine (integral_congr_ae ?_).trans_le h
  exact ((hF f).coeFn_toLp).mono fun x hx => congrArg (fun t : ℝ => t^2) hx

/-- The bounded averaging map evaluates as the integral of the actual
square-integrable state for almost every first coordinate. -/
theorem productL2Mean_ae (f : Lp ℝ 2 (μ.prod γ)) :
    productL2Mean μ γ f =ᵐ[μ] fun x => ∫ y, f (x,y) ∂γ := by
  exact ((memLp_square_fibre_average μ γ (Lp.memLp f)).1).coeFn_toLp

section Tensor

variable {τ : Measure Y} [SFinite τ]

omit [SFinite μ] in
private theorem memLp_product_tensor (f : Lp ℝ 2 μ) {η : Y → ℝ}
    (hη : MemLp η 2 τ) : MemLp (fun z : X × Y => f z.1 * η z.2) 2 (μ.prod τ) := by
  apply (memLp_two_iff_integrable_sq
    ((Lp.aestronglyMeasurable f).comp_fst.mul hη.aestronglyMeasurable.comp_snd)).mpr
  simpa only [Pi.mul_apply, mul_pow] using (Lp.memLp f).integrable_sq.mul_prod hη.integrable_sq

/-- Tensor with a fixed square-integrable factor, allowing a different
factor measure from the one used for averaging. -/
noncomputable def productL2TensorRight {η : Y → ℝ} (hη : MemLp η 2 τ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.prod τ) := by
  let F (f : Lp ℝ 2 μ) (z : X × Y) := f z.1 * η z.2
  have hF (f : Lp ℝ 2 μ) := memLp_product_tensor μ f hη
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 (μ.prod τ) :=
    { toFun := fun f => (hF f).toLp (F f)
      map_add' f g := by
        rw [← MemLp.toLp_add (hF f) (hF g)]
        apply MemLp.toLp_congr
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f g)] with z hz
        change (f+g) z.1 * η z.2 = f z.1 * η z.2 + g z.1 * η z.2
        rw [hz, Pi.add_apply, add_mul]
      map_smul' c f := by
        change _ = c • _
        rw [← MemLp.toLp_const_smul c (hF f)]
        apply MemLp.toLp_congr
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c f)] with z hz
        change (c • f) z.1 * η z.2 = c • (f z.1 * η z.2)
        rw [hz, Pi.smul_apply, smul_mul_assoc] }
  let B := ‖hη.toLp η‖
  refine L.mkContinuous B fun f => ?_
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ‖L f‖^2 ≤ (‖hη.toLp η‖ * ‖f‖)^2
  rw [mul_pow, ← integral_square_eq_norm_sq, ← integral_square_eq_norm_sq, ← integral_square_eq_norm_sq]
  apply le_of_eq
  calc
    (∫ z, (L f z)^2 ∂μ.prod τ) = ∫ z, (f z.1)^2 * (η z.2)^2 ∂μ.prod τ := by
      apply integral_congr_ae
      filter_upwards [(hF f).coeFn_toLp] with z hz
      change (L f) z = F f z at hz
      rw [hz, mul_pow]
    _ = (∫ y, (η y)^2 ∂τ) * (∫ x, (f x)^2 ∂μ) := by
      exact (integral_prod_mul (μ := μ) (ν := τ) (fun x => (f x)^2)
        (fun y => (η y)^2)).trans (mul_comm _ _)
    _ = _ := by
      rw [integral_congr_ae (hη.coeFn_toLp.symm.mono fun _ h => congrArg (fun t : ℝ => t^2) h)]

/-- The tensor lift equals the product of the chosen representatives almost everywhere. -/
theorem productL2TensorRight_ae {η : Y → ℝ} (hη : MemLp η 2 τ) (f : Lp ℝ 2 μ) :
    productL2TensorRight μ hη f =ᵐ[μ.prod τ] fun z => f z.1 * η z.2 :=
  (memLp_product_tensor μ f hη).coeFn_toLp

end Tensor

section FactorPairing

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) [SFinite μ] {γ : Measure Y} [SFinite γ]
  {ψ : Y → ℝ}

private theorem ae_productL2FactorPairing_integrable_and_sq_le
    (hψ : MemLp ψ 2 γ) {f : X × Y → ℝ} (hf : MemLp f 2 (μ.prod γ)) :
    ∀ᵐ x ∂μ, Integrable (fun y => ψ y * f (x,y)) γ ∧
      (∫ y, ψ y * f (x,y) ∂γ)^2 ≤ (∫ y, (ψ y)^2 ∂γ)*(∫ y, (f (x,y))^2 ∂γ) := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.integrable_sq.prod_right_ae] with x hx hi
  have h := integrable_weighted_pairing_and_integral_sq_le γ
    (fun _ => 1) (fun y => f (x,y)) ψ aestronglyMeasurable_const hx hψ.aestronglyMeasurable
    (ae_of_all _ fun _ => zero_le_one)
    (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using hψ.integrable_sq)
  simpa only [one_mul, mul_one, mul_comm] using h

private theorem memLp_productL2FactorPairing (hψ : MemLp ψ 2 γ)
    {f : X × Y → ℝ} (hf : MemLp f 2 (μ.prod γ)) :
    MemLp (fun x => ∫ y, ψ y * f (x,y) ∂γ) 2 μ ∧
      (∫ x, (∫ y, ψ y * f (x,y) ∂γ)^2 ∂μ) ≤
        (∫ y, (ψ y)^2 ∂γ) * ∫ z, (f z)^2 ∂μ.prod γ := by
  let F (x : X) := ∫ y, ψ y * f (x,y) ∂γ
  let G (x : X) := ∫ y, (f (x,y))^2 ∂γ
  let K := ∫ y, (ψ y)^2 ∂γ
  have hF : AEStronglyMeasurable F μ :=
    (hψ.aestronglyMeasurable.comp_snd.mul hf.aestronglyMeasurable).integral_prod_right'
  have hG : Integrable G μ := hf.integrable_sq.integral_prod_left
  have hle : ∀ᵐ x ∂μ, (F x)^2 ≤ K*G x :=
    (ae_productL2FactorPairing_integrable_and_sq_le μ hψ hf).mono fun _ hx => hx.2
  have hiF : Integrable (fun x => (F x)^2) μ :=
    (hG.const_mul K).mono' (hF.pow 2) (hle.mono fun x hx => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq hF).mpr hiF, ?_⟩
  rw [integral_prod _ hf.integrable_sq, ← integral_const_mul]
  exact integral_mono_ae hiF (hG.const_mul K) hle

/-- Pairing the factor of an (L^2) product state with a fixed (L^2)
profile defines a bounded operator into the price pivot. -/
noncomputable def productL2FactorPairing (hψ : MemLp ψ 2 γ) :
    Lp ℝ 2 (μ.prod γ) →L[ℝ] Lp ℝ 2 μ := by
  let F (f : Lp ℝ 2 (μ.prod γ)) (x : X) := ∫ y, ψ y * f (x,y) ∂γ
  have hF (f : Lp ℝ 2 (μ.prod γ)) : MemLp (F f) 2 μ :=
    (memLp_productL2FactorPairing μ hψ (Lp.memLp f)).1
  let L : Lp ℝ 2 (μ.prod γ) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun f := (hF f).toLp (F f)
      map_add' f g := by
        rw [← MemLp.toLp_add (hF f) (hF g)]
        apply MemLp.toLp_congr
        filter_upwards [Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_add f g),
          ae_productL2FactorPairing_integrable_and_sq_le μ hψ (Lp.memLp f),
          ae_productL2FactorPairing_integrable_and_sq_le μ hψ (Lp.memLp g)] with x hx hf hg
        change (∫ y, ψ y * (f+g) (x,y) ∂γ) =
          (∫ y, ψ y * f (x,y) ∂γ) + (∫ y, ψ y * g (x,y) ∂γ)
        have he : (fun y => ψ y * (f+g) (x,y)) =ᵐ[γ]
            fun y => ψ y * f (x,y) + ψ y * g (x,y) :=
          hx.mono fun y hy => by
            change (f+g) (x,y) = (f (x,y)+g (x,y)) at hy
            change ψ y * (f+g) (x,y) = ψ y * f (x,y) + ψ y * g (x,y)
            rw [hy, mul_add]
        rw [integral_congr_ae he, integral_add hf.1 hg.1]
      map_smul' c f := by
        change _ = c • _
        rw [← MemLp.toLp_const_smul c (hF f)]
        apply MemLp.toLp_congr
        filter_upwards [Measure.ae_ae_eq_curry_of_prod (Lp.coeFn_smul c f)] with x hx
        change (∫ y, ψ y * (c • f) (x,y) ∂γ) = c • (∫ y, ψ y * f (x,y) ∂γ)
        have he : (fun y => ψ y * (c • f) (x,y)) =ᵐ[γ] fun y => c • (ψ y * f (x,y)) :=
          hx.mono fun y hy => by
            change (c • f) (x,y) = c • f (x,y) at hy
            change ψ y * (c • f) (x,y) = c • (ψ y * f (x,y))
            rw [hy, mul_smul_comm]
        rw [integral_congr_ae he, integral_smul] }
  let K := ∫ y, (ψ y)^2 ∂γ
  have hK : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  refine L.mkContinuous (Real.sqrt K) (fun f => ?_)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt hK, ← integral_square_eq_norm_sq, ← integral_square_eq_norm_sq]
  have h := (memLp_productL2FactorPairing μ hψ (Lp.memLp f)).2
  refine (integral_congr_ae ?_).trans_le h
  exact ((hF f).coeFn_toLp).mono fun x hx => congrArg (fun t : ℝ => t^2) hx

/-- The bounded operator agrees almost everywhere with the fibre integral. -/
theorem productL2FactorPairing_ae (hψ : MemLp ψ 2 γ) (f : Lp ℝ 2 (μ.prod γ)) :
    productL2FactorPairing μ hψ f =ᵐ[μ] fun x => ∫ y, ψ y * f (x,y) ∂γ :=
  ((memLp_productL2FactorPairing μ hψ (Lp.memLp f)).1).coeFn_toLp

end FactorPairing

section OperatorNorms

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) [SFinite μ] {γ : Measure Y} [SFinite γ]

/-- The fibre pairing has operator norm at most the factor profile's square norm root. -/
theorem norm_productL2FactorPairing_le {ψ : Y → ℝ} (hψ : MemLp ψ 2 γ) :
    ‖productL2FactorPairing μ hψ‖ ≤ Real.sqrt (∫ y, (ψ y)^2 ∂γ) := by
  unfold productL2FactorPairing
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- The norm of the tensor lift is controlled by the norm of its factor profile. -/
theorem norm_productL2TensorRight_le {ψ : Y → ℝ} (hψ : MemLp ψ 2 γ) :
    ‖productL2TensorRight μ hψ‖ ≤ ‖hψ.toLp ψ‖ := by
  unfold productL2TensorRight
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

end OperatorNorms

end DufetelleMath.MeasureTheory
