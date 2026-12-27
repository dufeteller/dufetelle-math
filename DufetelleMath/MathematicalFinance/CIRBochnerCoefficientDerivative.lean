/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCoefficientShiftLinearity
import Foundations.Analysis.HigherTranslationDerivatives
import DufetelleMath.MathematicalFinance.CIRPriceCoefficientTaylor
import Foundations.Analysis.BochnerUniformTaylor

/-! Smooth price translation of physical coefficient classes in bounded time norm. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "P" => fun d : ℝ => cirPriceShiftCoefficientMap hν hr j d heavy

/-- The bounded coefficient translation acts identically at displacement zero. -/
theorem cirPriceShiftCoefficientMap_zero : P 0 = ContinuousLinearMap.id ℝ B := by
  ext b : 1
  apply Lp.ext
  simpa only [cirPriceShiftCoefficientMap_apply,add_zero,Prod.mk.eta,ContinuousLinearMap.id_apply]
    using cirPriceShiftCoefficient_ae hν hr j 0 heavy b

/-- The essential-supremum coefficient translations compose by addition. -/
theorem cirPriceShiftCoefficientMap_add (d e : ℝ) : P (d+e) = (P d).comp (P e) := by
  ext b : 1
  apply Lp.ext
  let q := quasiMeasurePreserving_cirPriceShift hν hr j d heavy
  filter_upwards [cirPriceShiftCoefficient_ae hν hr j (d+e) heavy b,
    cirPriceShiftCoefficient_ae hν hr j d heavy (P e b),
    q.ae_eq_comp (cirPriceShiftCoefficient_ae hν hr j e heavy b)] with z hab ha hb
  change P (d+e) b z = b (z.1+(d+e),z.2) at hab
  change P d (P e b) z = P e b (z.1+d,z.2) at ha
  change P e b (z.1+d,z.2) = b (z.1+d+e,z.2) at hb
  change P (d+e) b z = P d (P e b) z
  rw [hab,ha,hb,add_assoc]

variable {α : Type*} [MeasurableSpace α] (τ : Measure α)

local notation "W" => ↥(Lp B ⊤ τ)

/-- Translate each spatial coefficient in a bounded time family by the
same price displacement. -/
noncomputable def cirBochnerPriceShiftCoefficient (d : ℝ) : W →L[ℝ] W :=
  (P d).compLpL ⊤ τ

theorem cirBochnerPriceShiftCoefficient_zero : cirBochnerPriceShiftCoefficient hν hr j heavy τ 0 =
    ContinuousLinearMap.id ℝ W := by
  dsimp only [cirBochnerPriceShiftCoefficient]
  have h := cirPriceShiftCoefficientMap_zero hν hr j heavy
  change cirPriceShiftCoefficientMap hν hr j 0 heavy = ContinuousLinearMap.id ℝ B at h
  rw [h,compLpL_id]

theorem cirBochnerPriceShiftCoefficient_add (d e : ℝ) :
    cirBochnerPriceShiftCoefficient hν hr j heavy τ (d+e) =
      (cirBochnerPriceShiftCoefficient hν hr j heavy τ d).comp
        (cirBochnerPriceShiftCoefficient hν hr j heavy τ e) := by
  dsimp only [cirBochnerPriceShiftCoefficient]
  have h := cirPriceShiftCoefficientMap_add hν hr j heavy d e
  change cirPriceShiftCoefficientMap hν hr j (d+e) heavy = (P d).comp (P e) at h
  rw [h,compLpL_comp]

/-- A time-uniform Lipschitz bound on the price derivative gives strong
differentiability of the coefficient orbit in the bounded time norm. -/
theorem hasDerivAt_cirBochnerPriceShiftCoefficient_zero (u v : W) (f : α → ℝ × ℝ → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ᵐ t ∂τ, (u t =ᵐ[μe] f t) ∧
      (v t =ᵐ[μe] fun z => deriv (fun x => f t (x,z.2)) z.1) ∧
      (∀ y, Differentiable ℝ (fun x => f t (x,y))) ∧
      (∀ x y z, ‖deriv (fun s => f t (s,z)) x-deriv (fun s => f t (s,z)) y‖ ≤ K*|x-y|)) :
    HasDerivAt (fun d => cirBochnerPriceShiftCoefficient hν hr j heavy τ d u) v 0 := by
  refine hasDerivAt_bochnerTopTranslation_of_uniform_remainder P
    (cirPriceShiftCoefficientMap_zero hν hr j heavy) u v hK fun d => ?_
  filter_upwards [hf] with t ht
  exact norm_cirPriceShiftCoefficient_taylorRemainder_le hν hr j d heavy (u t) (v t) (f t)
    ht.1 ht.2.1 ht.2.2.1 hK ht.2.2.2

/-- A chain of bounded time-field derivatives yields a smooth coefficient
orbit with the specified derivatives. One additional derivative ensures
continuity of the final orbit. -/
theorem contDiff_cirBochnerPriceShiftCoefficient_of_derivativeChain (u : ℕ → W) (n : ℕ)
    (h : ∀ k ≤ n, HasDerivAt (fun d => cirBochnerPriceShiftCoefficient hν hr j heavy τ d (u k))
      (u (k+1)) 0) :
    ContDiff ℝ n (fun d => cirBochnerPriceShiftCoefficient hν hr j heavy τ d (u 0)) ∧
      ∀ k ≤ n, iteratedDeriv k (fun d => cirBochnerPriceShiftCoefficient hν hr j heavy τ d (u 0)) =
        fun d => cirBochnerPriceShiftCoefficient hν hr j heavy τ d (u k) := by
  let Q := cirBochnerPriceShiftCoefficient hν hr j heavy τ
  let hAdd := cirBochnerPriceShiftCoefficient_add hν hr j heavy τ
  refine contDiff_translationOrbit_of_derivativeChain Q hAdd u n ?_ fun k hk => h k hk.le
  intro k hk
  exact continuous_iff_continuousAt.mpr fun d =>
    (hasDerivAt_translationOrbit Q hAdd _ _ (h k hk) d).continuousAt

end DufetelleMath.MathematicalFinance
