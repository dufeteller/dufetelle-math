/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceTimeAssembly
import Foundations.Analysis.WeakDerivativeSections
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Smooth bounded market-price derivatives in the complete scalar time jet space. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff NNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

private theorem smooth_price_weak_test (u v : ℝ → ℝ) (hv : Continuous v)
    (hD : ∀ x, HasDerivAt u (v x) x) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x, v x*φ x) = -(∫ x, u x*deriv φ x) := by
  have hC : ContDiff ℝ 1 u := contDiff_one_iff_deriv.2
    ⟨fun x => (hD x).differentiableAt,hv.congr (fun x => (hD x).deriv.symm)⟩
  exact LSV.ac_weak_derivative_test (fun _ _ => hC.contDiffOn.absolutelyContinuousOnInterval)
    (ae_of_all _ fun x => (hD x).deriv) φ hφ hφC

variable {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
variable [IsFiniteMeasure ((volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ w))]
variable {T : ℝ} (hT : 0 ≤ T)

local notation "μ" => (Measure.withDensity (volume : Measure ℝ) (ENNReal.ofReal ∘ w))
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "A" => BoundedContinuousFunction ℝ ℝ
local notation "I" => (BoundedContinuousFunction.toLp 2 μ ℝ : A →L[ℝ] H)

/-- A uniformly bounded smooth market jet supplies both the strong and
square-time coordinates with a bound depending only on the price mass and horizon. -/
theorem exists_weightedScalarPriceTimeJet_of_smooth (s : ℕ) (u : Fin (s+2) → C(Θ,A))
    {B : ℝ} (hB : 0 ≤ B) (hU : ∀ k, ‖u k‖ ≤ B)
    (hD : ∀ (t : Θ) (k : Fin (s+1)) x,
      HasDerivAt (fun y => u k.castSucc t y) (u k.succ t x) x) :
    let C := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal⁻¹)
    ∃ U : weightedScalarPriceTimeJet hw hp hT s,
      ‖U‖ ≤ max (C*B) ((s+2 : ℝ)*(Real.sqrt T*(C*B))) ∧
      (∀ t (k : Fin (s+1)), (U.val.1 t).val k =ᵐ[volume] u k.castSucc t) ∧
      (∀ᵐ t ∂τ, ∀ k : Fin (s+2), (U.val.2 t).val k =ᵐ[volume] u k (clampTimeInterval hT t)) := by
  intro C
  let c (k : Fin (s+2)) : C(Θ,H) := ⟨fun t => I (u k t), (I).continuous.comp (u k).continuous⟩
  let f (k : Fin (s+2)) : Lp H 2 τ := clampedContinuousTimeToLp hT (c k)
  have hNorm : ‖I‖ ≤ C := BoundedContinuousFunction.toLp_norm_le μ
  have hC : 0 ≤ C := (norm_nonneg I).trans hNorm
  have hPrice : volume ≪ μ := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  have hRep (k : Fin (s+2)) (t : Θ) : c k t =ᵐ[volume] u k t :=
    hPrice.ae_eq (BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (u k t))
  have hCoord (k : Fin (s+2)) : ‖c k‖ ≤ C*B := by
    refine (ContinuousMap.norm_le (c k) (mul_nonneg hC hB)).mpr fun t => ?_
    have hb : ‖u k t‖ ≤ B := (ContinuousMap.norm_coe_le_norm (u k) t).trans (hU k)
    exact ((I).le_opNorm _).trans (mul_le_mul hNorm hb (norm_nonneg _) hC)
  have hF (k : Fin (s+2)) : ‖f k‖ ≤ Real.sqrt T*(C*B) :=
    (norm_clampedContinuousTimeToLp_le hT (c k)).trans (mul_le_mul_of_nonneg_left (hCoord k) (Real.sqrt_nonneg _))
  have hMatch (k : Fin (s+2)) : f k =ᵐ[τ] (fun t => c k (clampTimeInterval hT t)) :=
    clampedContinuousTimeToLp_ae hT (c k)
  have hStrong (t : Θ) (i : Fin (s+1)) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
      (∫ x, c i.succ t x*φ x) = -(∫ x, c i.castSucc t x*deriv φ x) := by
    have he := smooth_price_weak_test (u i.castSucc t) (u i.succ t) (u i.succ t).continuous (hD t i) φ hφ hφC
    exact (integral_congr_ae ((hRep i.succ t).mono fun x hx => congrArg (·*φ x) hx)).trans
      (he.trans (congrArg Neg.neg ((integral_congr_ae ((hRep i.castSucc t).mono
        fun x hx => congrArg (·*deriv φ x) hx)).symm)))
  have hfAll : ∀ᵐ t ∂τ, ∀ k : Fin (s+2), f k t = c k (clampTimeInterval hT t) := ae_all_iff.2 hMatch
  have hWeak : ∀ᵐ t ∂τ, ∀ (i : Fin (s+1)) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f i.succ t x*φ x) = -(∫ x, f i.castSucc t x*deriv φ x) := by
    filter_upwards [hfAll] with t ht
    intro i φ hφ hφC
    exact (congrArg (fun z : H => ∫ x, z x*φ x) (ht i.succ)).trans
      ((hStrong _ i φ hφ hφC).trans
        (congrArg (fun z : H => -(∫ x, z x*deriv φ x)) (ht i.castSucc)).symm)
  have h := exists_weightedScalarPriceTimeJet_of_coordinates hw hp hT s (fun k => c k.castSucc) f
    (mul_nonneg hC hB) (fun k => hCoord k.castSucc) hF (fun k => (hMatch k.castSucc).symm)
    (fun t k => hStrong t k.castSucc) hWeak
  refine ⟨h.choose,h.choose_spec.1,fun t k => ?_,?_⟩
  · have hs : (h.choose.val.1 t).val k =ᵐ[volume] c k.castSucc t :=
      ae_of_all _ fun x => congrArg (fun z : H => z x) (h.choose_spec.2.1 t k)
    exact hs.trans (hRep k.castSucc t)
  · filter_upwards [h.choose_spec.2.2,hfAll] with t ht hf k
    have hs : (h.choose.val.2 t).val k =ᵐ[volume] c k (clampTimeInterval hT t) :=
      ae_of_all _ fun x => congrArg (fun z : H => z x) ((ht k).trans (hf k))
    exact hs.trans (hRep k (clampTimeInterval hT t))

end DufetelleMath.Analysis
