/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TranslationGeneratorBound
import DufetelleMath.MathematicalFinance.CIRBochnerFluxSourceDifference

/-! The price translation group on normalized CIR flux-pair data. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

section

variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "P" => fun d => cirPriceShiftLp (E := ℝ) hν hr j d heavy

/-- The zero price shift acts as the identity on normalized fields. -/
theorem cirPriceShiftLp_zero : P 0 = ContinuousLinearMap.id ℝ H := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [cirPriceShiftLp_ae hν hr j 0 heavy f] with z hz
  simpa only [add_zero,Prod.mk.eta,ContinuousLinearMap.id_apply] using hz

/-- Successive price translations add their displacements. -/
theorem cirPriceShiftLp_add (s t : ℝ) : P (s+t) = (P s).comp (P t) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  let q := quasiMeasurePreserving_cirPriceShift hν hr j s heavy
  filter_upwards [cirPriceShiftLp_ae hν hr j (s+t) heavy f,cirPriceShiftLp_ae hν hr j s heavy (P t f),
    q.ae_eq_comp (cirPriceShiftLp_ae hν hr j t heavy f)] with z hst hs ht
  change P (s+t) f z = f (z.1+(s+t),z.2) at hst
  change P t f (z.1+s,z.2) = f (z.1+s+t,z.2) at ht
  change P (s+t) f z = P s (P t f) z
  rw [hst,hs,ht,add_assoc]

end

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "W" => (Lp (H × H) 2 τ : Type)

/-- The flux-pair translation is a group on the product of the weighted pivots. -/
theorem cirPriceShiftFluxPair_zero :
    cirPriceShiftFluxPair hν hr j 0 heavy = ContinuousLinearMap.id ℝ (H × H) := by
  apply ContinuousLinearMap.ext
  intro f
  change (cirPriceShiftLp (lt_trans zero_lt_one hν) hr j 0 heavy f.1,
    cirPriceShiftLp (lt_trans zero_lt_one hν) hr j 0 heavy f.2) = f
  have h₀ : cirPriceShiftLp (lt_trans zero_lt_one hν) hr j 0 heavy = ContinuousLinearMap.id ℝ H :=
    cirPriceShiftLp_zero (lt_trans zero_lt_one hν) hr j heavy
  rw [h₀]
  rfl

theorem cirPriceShiftFluxPair_add (s t : ℝ) :
    cirPriceShiftFluxPair hν hr j (s+t) heavy =
      (cirPriceShiftFluxPair hν hr j s heavy).comp (cirPriceShiftFluxPair hν hr j t heavy) := by
  apply ContinuousLinearMap.ext
  intro f
  change (cirPriceShiftLp (lt_trans zero_lt_one hν) hr j (s+t) heavy f.1,
    cirPriceShiftLp (lt_trans zero_lt_one hν) hr j (s+t) heavy f.2) = _
  have hAdd : cirPriceShiftLp (lt_trans zero_lt_one hν) hr j (s+t) heavy =
      (cirPriceShiftLp (lt_trans zero_lt_one hν) hr j s heavy).comp
        (cirPriceShiftLp (lt_trans zero_lt_one hν) hr j t heavy) :=
    cirPriceShiftLp_add (lt_trans zero_lt_one hν) hr j heavy s t
  rw [hAdd]
  rfl

theorem norm_cirPriceShiftFluxPair_le (d : ℝ) :
    ‖cirPriceShiftFluxPair hν hr j d heavy‖ ≤ Real.exp (|d|/2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _)
  intro v
  change max ‖cirPriceShiftLp (lt_trans zero_lt_one hν) hr j d heavy v.1‖
    ‖cirPriceShiftLp (lt_trans zero_lt_one hν) hr j d heavy v.2‖ ≤ _
  exact max_le
    ((cirPriceShiftLp_norm_le (lt_trans zero_lt_one hν) hr j d heavy v.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_nonneg _)))
    ((cirPriceShiftLp_norm_le (lt_trans zero_lt_one hν) hr j d heavy v.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_nonneg _)))

/-- Horizontal translation on time-square-integrable normalized source pairs. -/
noncomputable def cirBochnerPriceShiftFluxPair (d : ℝ) : W →L[ℝ] W :=
  (cirPriceShiftFluxPair hν hr j d heavy).compLpL 2 τ

theorem cirBochnerPriceShiftFluxPair_zero :
    cirBochnerPriceShiftFluxPair (T := T) hν hr j heavy 0 = ContinuousLinearMap.id ℝ W := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(cirPriceShiftFluxPair hν hr j 0 heavy).coeFn_compLpL f] with x hx
  change ((cirPriceShiftFluxPair hν hr j 0 heavy).compLpL 2 τ) f x = f x
  rw [hx,cirPriceShiftFluxPair_zero,ContinuousLinearMap.id_apply]

theorem cirBochnerPriceShiftFluxPair_add (s t : ℝ) :
    cirBochnerPriceShiftFluxPair (T := T) hν hr j heavy (s+t) =
      (cirBochnerPriceShiftFluxPair hν hr j heavy s).comp (cirBochnerPriceShiftFluxPair hν hr j heavy t) := by
  let A (d : ℝ) := cirPriceShiftFluxPair hν hr j d heavy
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [(A (s+t)).coeFn_compLpL f,(A s).coeFn_compLpL ((A t).compLpL 2 τ f),
    (A t).coeFn_compLpL f] with z hst hs ht
  change (A (s+t)).compLpL 2 τ f z = (A s).compLpL 2 τ ((A t).compLpL 2 τ f) z
  rw [hst,hs,ht,show A (s+t) = (A s).comp (A t) from cirPriceShiftFluxPair_add hν hr j heavy s t]
  rfl

/-- The price shift costs at most (e^{|d|/2}) in the normalized Bochner data norm. -/
theorem norm_cirBochnerPriceShiftFluxPair_le (d : ℝ) :
    ‖cirBochnerPriceShiftFluxPair (T := T) hν hr j heavy d‖ ≤ Real.exp (|d|/2) :=
  ((cirPriceShiftFluxPair hν hr j d heavy).norm_compLpL_le (p := 2) (μ := τ)).trans
    (norm_cirPriceShiftFluxPair_le hν hr j heavy d)

/-- A strong price derivative of normalized flux-pair data gives
the first-order Bochner increment used by the physical evolution. -/
theorem norm_cirBochnerPriceShiftFluxPair_sub_le_of_deriv (f fₓ : W)
    (hf : HasDerivAt (fun d => cirBochnerPriceShiftFluxPair hν hr j heavy d f) fₓ 0) (d : ℝ) :
    ‖cirBochnerPriceShiftFluxPair hν hr j heavy d f-f‖ ≤
      (Real.exp (|d|/2)*‖fₓ‖) * |d| := by
  let A := cirBochnerPriceShiftFluxPair (T := T) hν hr j heavy
  have hA (s : ℝ) : ‖A s‖ ≤ Real.exp ((1/2 : ℝ)*|s|) := by
    rw [show (1/2 : ℝ)*|s| = |s|/2 by ring]
    exact norm_cirBochnerPriceShiftFluxPair_le hν hr j heavy s
  have e : (1/2 : ℝ)*|d| = |d|/2 := by ring
  simpa only [e] using norm_translationOrbit_sub_le A (cirBochnerPriceShiftFluxPair_zero hν hr j heavy)
    (cirBochnerPriceShiftFluxPair_add hν hr j heavy) (show 0 ≤ (1/2 : ℝ) by norm_num) hA f fₓ hf d

end

end DufetelleMath.MathematicalFinance
