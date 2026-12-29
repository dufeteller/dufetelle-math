/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LpOrbitParameter
import DufetelleMath.MathematicalFinance.CIRMovingPricePath

/-! A space-time price coefficient acts linearly and contractively on each Bochner pivot. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι : Type*} [TopologicalSpace ι] (μ : Measure (ℝ × ℝ))
local notation "X" => BoundedContinuousFunction (ι × ℝ) ℝ
local notation "H" => (Lp ℝ 2 μ : Type)

private theorem measurable_priceSlice (a : X) (t : ι) :
    Measurable (fun x : ℝ => a (t,x)) :=
  (a.continuous.comp (continuous_const.prodMk continuous_id)).measurable

private theorem abs_priceSlice_le (a : X) (t : ι) (x : ℝ) : |a (t,x)| ≤ ‖a‖ :=
  a.norm_coe_le_norm (t,x)

noncomputable def cirMovingPriceAction (a : X) (t : ι) : H →L[ℝ] H :=
  cirMovingPriceMap μ (measurable_priceSlice a t) (abs_priceSlice_le a t)

theorem cirMovingPriceAction_ae (a : X) (t : ι) (u : H) :
    cirMovingPriceAction μ a t u =ᵐ[μ] fun z => a (t,z.1) * u z :=
  cirMovingPriceMap_ae μ (measurable_priceSlice a t) (abs_priceSlice_le a t) u

theorem norm_cirMovingPriceAction_le (a : X) (t : ι) :
    ‖cirMovingPriceAction μ a t‖ ≤ ‖a‖ :=
  norm_cirMovingPriceMap_le μ (measurable_priceSlice a t) (abs_priceSlice_le a t)

variable (τ : Measure ℝ) (e : ℝ → ι)

theorem exists_cirMovingTimeMultiplier (he : Continuous e) :
    ∃ B : X →L[ℝ] Lp H 2 τ →L[ℝ] Lp H 2 τ, ‖B‖ ≤ 1 ∧
      ∀ a u, B a u =ᵐ[τ] fun t => cirMovingPriceAction μ a (e t) (u t) := by
  refine exists_lpOrbitParameter (fun a t => cirMovingPriceAction μ a (e t)) ?_ ?_ ?_
    zero_le_one ?_
  · intro a b t u
    apply Lp.ext
    filter_upwards [cirMovingPriceAction_ae μ (a+b) (e t) u,
      cirMovingPriceAction_ae μ a (e t) u,cirMovingPriceAction_ae μ b (e t) u,
      Lp.coeFn_add (cirMovingPriceAction μ a (e t) u) (cirMovingPriceAction μ b (e t) u)]
      with z h₁ h₂ h₃ h₄
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]
    exact add_mul _ _ _
  · intro r a t u
    apply Lp.ext
    filter_upwards [cirMovingPriceAction_ae μ (r • a) (e t) u,
      cirMovingPriceAction_ae μ a (e t) u,Lp.coeFn_smul r (cirMovingPriceAction μ a (e t) u)]
      with z h₁ h₂ h₃
    rw [h₁,h₃,Pi.smul_apply,h₂]
    exact mul_assoc _ _ _
  · intro a u
    exact (continuous_cirMovingPriceMap_apply μ (fun t x => a (e t,x))
      (fun t => measurable_priceSlice a (e t)) (fun t => abs_priceSlice_le a (e t))
      (fun x => a.continuous.comp (he.prodMk continuous_const))
      (continuous_const (y := u))).aestronglyMeasurable
  · intro a t
    rw [one_mul]
    exact norm_cirMovingPriceAction_le μ a (e t)

end DufetelleMath.MathematicalFinance
