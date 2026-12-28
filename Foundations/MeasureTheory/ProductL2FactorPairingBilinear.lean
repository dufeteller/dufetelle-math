/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.ProductL2Mean

/-! The original-gamma factor pairing as a bounded bilinear map of both coordinates. -/

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (γ : Measure Y) [SFinite μ] [SFinite γ]

local notation "A" => (Lp ℝ 2 γ : Type _)
local notation "V" => (Lp ℝ 2 (μ.prod γ) : Type _)
local notation "H" => (Lp ℝ 2 μ : Type _)

private theorem norm_productL2FactorPairing_lp_profile_le (a : A) :
    ‖productL2FactorPairing μ (Lp.memLp a)‖ ≤ ‖a‖ := by
  have he : (∫ y, (a y)^2 ∂γ) = ‖a‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun _ => by simp [pow_two])
  simpa only [he, Real.sqrt_sq (norm_nonneg a)] using norm_productL2FactorPairing_le μ (Lp.memLp a)

/-- The factor-pairing operator is linear in an actual gamma square-integrable
profile, with operator norm at most one as a bilinear map. -/
noncomputable def productL2FactorPairingBilinear : A →L[ℝ] V →L[ℝ] H := by
  let P (a : A) : V →L[ℝ] H := productL2FactorPairing μ (Lp.memLp a)
  have hp (a : A) (f : V) : P a f =ᵐ[μ] fun x => ∫ y, a y*f (x,y) ∂γ :=
    productL2FactorPairing_ae μ (Lp.memLp a) f
  let L : A →ₗ[ℝ] V →L[ℝ] H :=
    { toFun := P
      map_add' a b := by
        ext f : 1
        apply Lp.ext
        have hf := Lp.memLp f
        filter_upwards [hp (a+b) f,hp a f,hp b f,Lp.coeFn_add (P a f) (P b f),
          hf.aestronglyMeasurable.prodMk_left,hf.integrable_sq.prod_right_ae] with x h₀ h₁ h₂ h₃ h₄ h₅
        have hSquare := (memLp_two_iff_integrable_sq h₄).mpr h₅
        change P (a+b) f x = (P a f+P b f) x
        rw [h₀,h₃,Pi.add_apply,h₁,h₂]
        have ia : Integrable (fun y => a y*f (x,y)) γ := (Lp.memLp a).integrable_mul hSquare
        have ib : Integrable (fun y => b y*f (x,y)) γ := (Lp.memLp b).integrable_mul hSquare
        calc
          _ = ∫ y, a y*f (x,y)+b y*f (x,y) ∂γ := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add a b] with y hy
            rw [hy,Pi.add_apply,add_mul]
          _ = _ := integral_add ia ib
      map_smul' c a := by
        ext f : 1
        apply Lp.ext
        filter_upwards [hp (c • a) f,hp a f,Lp.coeFn_smul c (P a f)] with x h₀ h₁ h₂
        change P (c • a) f x = (c • P a f) x
        rw [h₀,h₂,Pi.smul_apply,h₁,smul_eq_mul,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c a] with y hy
        rw [hy,Pi.smul_apply,smul_eq_mul,mul_assoc] }
  refine L.mkContinuous 1 fun a => ?_
  change ‖P a‖ ≤ 1*‖a‖
  simpa only [one_mul] using norm_productL2FactorPairing_lp_profile_le μ γ a

theorem productL2FactorPairingBilinear_apply (a : A) :
    productL2FactorPairingBilinear μ γ a = productL2FactorPairing μ (Lp.memLp a) := rfl

theorem norm_productL2FactorPairingBilinear_le : ‖productL2FactorPairingBilinear μ γ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
    (norm_productL2FactorPairing_lp_profile_le μ γ a).trans_eq (one_mul _).symm

end DufetelleMath.MeasureTheory
