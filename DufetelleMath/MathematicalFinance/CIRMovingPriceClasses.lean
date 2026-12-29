/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingScalarRow
import DufetelleMath.MathematicalFinance.CIRStationaryBoundedPricePath
import DufetelleMath.MathematicalFinance.CIRJointIncrementClasses

/-! A continuous surface and its price drift supply the scalar
coefficient paths. No continuity of the correlation in the uniform
price norm is used for the scalar problem. -/
open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {a₀ a₁ r B T : ℝ} (j : ℤ)
    (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
    (d : Icc (0:ℝ) T → CIRMovingDriftAt B)
local notation "Θ" => Icc (0:ℝ) T
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j:ℝ))
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "U" => BoundedContinuousFunction ℝ ℝ

open private currentBoundedClass from DufetelleMath.MathematicalFinance.CIRJointIncrementClasses

structure CIRMovingScalarData where
  a : C(Θ,B₀)
  D : C(Θ,B₀)
  L : C(Θ,B₀)
  c : Θ → B₀
  variance : ∀ t, a t =ᵐ[w] (s t).a
  drift : ∀ t, D t =ᵐ[w] (d t).D
  score : ∀ t, L t =ᵐ[w] (d t).score
  cross : ∀ t, c t =ᵐ[w] (d t).c
  upper : ∀ t, ‖a t‖ ≤ a₁
  driftBound : ∀ t, ‖D t‖ ≤ B
  scoreBound : ∀ t, ‖L t‖ ≤ B

theorem exists_cirMovingScalarData (hT : 0 ≤ T) (h : HasCIRMovingPricePath s d)
    (a D : C(Θ,U)) (ha : ∀ t x, a t x = (s t).a x) (hD : ∀ t x, D t x = (d t).D x) :
    Nonempty (CIRMovingScalarData j s d) := by
  let t₀ : Θ := ⟨0,le_rfl,hT⟩
  have hb := (d t₀).nonneg
  have hL := currentBoundedClass w (d t₀).score (d t₀).measurable_score hb (d t₀).bound_score
  have hc (t : Θ) := currentBoundedClass w (d t).c (d t).smooth_c.continuous.measurable hb (d t).abs_c
  let l := Classical.choose hL
  let c (t : Θ) := Classical.choose (hc t)
  let A := cirBoundedPriceCoefficientPath (j:ℝ) a
  let F := cirBoundedPriceCoefficientPath (j:ℝ) D
  refine ⟨⟨A,F,ContinuousMap.const Θ l,c,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro t
    exact (cirBoundedPriceCoefficient_ae (j:ℝ) (a t)).trans (ae_of_all _ (ha t))
  · intro t
    exact (cirBoundedPriceCoefficient_ae (j:ℝ) (D t)).trans (ae_of_all _ (hD t))
  · intro t
    exact Filter.EventuallyEq.trans (Classical.choose_spec hL).2 (ae_of_all _ fun x => congrFun (h.score t₀ t) x)
  · exact fun t => (Classical.choose_spec (hc t)).2
  · intro t
    have hu : ‖a t‖ ≤ a₁ := by
      apply (BoundedContinuousFunction.norm_le (s t).upper_pos.le).mpr
      intro x
      rw [Real.norm_eq_abs,ha,abs_of_pos ((s t).positive.trans_le ((s t).bounds x).1)]
      exact ((s t).bounds x).2
    exact ((cirBoundedPriceCoefficient (j:ℝ)).le_of_opNorm_le (norm_cirBoundedPriceCoefficient_le (j:ℝ))
      (a t)).trans ((one_mul _).le.trans hu)
  · intro t
    have hu : ‖D t‖ ≤ B := by
      apply (BoundedContinuousFunction.norm_le hb).mpr
      intro x
      rw [Real.norm_eq_abs,hD]
      exact (d t).abs_D x
    exact ((cirBoundedPriceCoefficient (j:ℝ)).le_of_opNorm_le (norm_cirBoundedPriceCoefficient_le (j:ℝ))
      (D t)).trans ((one_mul _).le.trans hu)
  · exact fun _ => (Classical.choose_spec hL).1

end DufetelleMath.MathematicalFinance
